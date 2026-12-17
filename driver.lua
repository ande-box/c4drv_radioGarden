-- Radio Garden MSP Driver for Control4 - build 36
-- Consolidation & hot-path pass (no behaviour change):
--   MEDIA_INFO dedupe + single XML parse, variadic dbg, UpdateRoom dedupe (force on GetQueue/GetDashboard),
--   precomputed globe image sets, shared row builders, bgGet, compact Places, trimmed vestigial state.
-- Transport model unchanged: Play=PROTOCOL (no-op while playing), Pause/Stop=ROOM.

local PROXY = 5001
local API = "https://radio.garden/api"
local DRIVER = "radiogarden"
local BUILD = 36
local ICON_SIZES = {20,30,40,50,60,70,80,90,100,110,120,130,140,150,300,400}
local DEVICE_ART = "controller://driver/" .. DRIVER .. "/icons/device/device_300.png"
local RB_HOSTS = { "de1.api.radio-browser.info", "nl1.api.radio-browser.info", "at1.api.radio-browser.info" }
local UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0 Safari/537.36"

local LOGO_TTL = 30 * 24 * 3600
local ART_TTL = 7 * 24 * 3600
local NEG_TTL = 6 * 3600
local LOGO_MAX, ART_MAX = 300, 500
local CHANNEL_IMG_MAX = 500
local MIRROR_COOLDOWN = 300
local MB_COOLDOWN = 120
local MB_MIN_GAP = 2
local RETRY_DELAY = 3000
local MAX_RETRY = 1
local RECENT_MAX, SEARCH_MAX = 30, 20

local Tickets = {}
local Places = nil
local gPendingDelete = nil
local gEditingStationId = nil
local RoomQueue = {}
local RoomStation = {}
local RoomContext = {}
local Queues = {}
local LastPlayRoom = nil
local LastArt = {}
local LastChannelList = nil
local LastMediaInfo = {}
local LastRoomSig = {}
local ChannelImage = {}
local ChannelImageN = 0
local LogoPending = {}
local TrackPending = {}
local DeezerBlocked = false
local MirrorDown = {}
local MBBlockedUntil = 0
local MBLast = 0
local RetryCount = {}
local RetryTimer = {}
local HistoryTimers = {}
local LastPrune = 0
local CurError, CurTrackError = nil, nil
local VarsAdded, VarsLast = {}, {}
local SelfId = nil

-- Debug: variadic so nothing is concatenated when logging is off
local function debugOn()
  return Properties ~= nil and Properties["Debug Mode"] == "On"
end

local function dbg(...)
  if not debugOn() then return end
  local t = {}
  for i = 1, select("#", ...) do
    local v = select(i, ...)
    t[#t + 1] = tostring(v)
  end
  print("[RG] " .. table.concat(t, " "))
end

local function setError(msg)
  msg = msg or ""
  if CurError == msg then return end
  CurError = msg
  C4:UpdateProperty("Last Error", msg)
end

local function setTrackError(msg)
  msg = msg or ""
  if CurTrackError == msg then return end
  CurTrackError = msg
  C4:UpdateProperty("Track Info Error", msg)
end

-- Driver variables (programming hooks); written only on change
local function SetVar(name, value, vtype)
  vtype = vtype or "STRING"
  local s
  if vtype == "NUMBER" then s = tostring(tonumber(value) or 0)
  elseif vtype == "BOOL" then s = (value == true or value == "true") and "true" or "false"
  else s = tostring(value or "") end
  if VarsLast[name] == s then return end
  VarsLast[name] = s
  local v = s
  if vtype == "NUMBER" then v = tonumber(s) end
  if vtype == "BOOL" then v = (s == "true") end
  if not VarsAdded[name] then
    local ok, err = pcall(function() C4:AddVariable(name, v, vtype) end)
    if not ok then dbg("AddVariable", name, "failed:", err) end
    VarsAdded[name] = true
  end
  pcall(function() C4:SetVariable(name, v) end)
end

local function SetRoomVars(roomId)
  if not roomId then return end
  local it = RoomStation[roomId]
  local p = "Room_" .. tostring(roomId) .. "_"
  local q = RoomQueue[roomId]
  local playing = (q ~= nil and Queues[q] ~= nil and Queues[q].state == "PLAY")
  SetVar(p .. "Station", it and it.title or "")
  SetVar(p .. "Track", it and (it.trackTitle or "") or "")
  SetVar(p .. "URL", it and it.url or "")
  SetVar(p .. "Playing", playing, "BOOL")
end

local function SetGlobalVars(roomId)
  local it = roomId and RoomStation[roomId]
  local q = roomId and RoomQueue[roomId]
  local playing = (q ~= nil and Queues[q] ~= nil and Queues[q].state == "PLAY")
  SetVar("CurrentRoom", roomId and tostring(roomId) or "")
  SetVar("CurrentStation", it and it.title or "")
  SetVar("CurrentTrack", it and (it.trackSong or it.trackTitle or "") or "")
  SetVar("CurrentArtist", it and (it.trackArtist or "") or "")
  SetVar("CurrentURL", it and it.url or "")
  SetVar("CurrentArtURL", it and (it.trackImage or it.image or DEVICE_ART) or "")
  SetVar("Playing", playing, "BOOL")
end

local function dumpParams(t)
  local out = {}
  for k, v in pairs(t or {}) do
    if k ~= "ARGS" and k ~= "MEDIA_INFO" then out[#out + 1] = tostring(k) .. "=" .. tostring(v) end
  end
  return table.concat(out, " ")
end

local function XMLEncode(s)
  if s == nil then return "" end
  s = tostring(s)
  s = s:gsub("&", "&amp;"):gsub("<", "&lt;"):gsub(">", "&gt;"):gsub('"', "&quot;"):gsub("'", "&apos;")
  return s
end

-- Table values are pre-built XML chunks unless tagSubTables=true
local function XMLTag(strName, tParams, tagSubTables, xmlEncodeElements)
  local out = {}
  if type(strName) == "table" and tParams == nil then tParams = strName; strName = nil end
  if strName then out[#out + 1] = "<" .. strName .. ">" end
  if type(tParams) == "table" then
    for k, v in pairs(tParams) do
      if type(v) == "table" then
        if tagSubTables == true then out[#out + 1] = XMLTag(k, v, true, xmlEncodeElements)
        else out[#out + 1] = table.concat(v) end
      else
        if xmlEncodeElements ~= false then out[#out + 1] = "<" .. k .. ">" .. XMLEncode(v) .. "</" .. k .. ">"
        else out[#out + 1] = "<" .. k .. ">" .. tostring(v) .. "</" .. k .. ">" end
      end
    end
  elseif tParams then
    if xmlEncodeElements ~= false then out[#out + 1] = XMLEncode(tParams) else out[#out + 1] = tostring(tParams) end
  end
  if strName then out[#out + 1] = "</" .. strName .. ">" end
  return table.concat(out)
end

local function utf8Codes(s)
  local cps, i, n = {}, 1, #s
  while i <= n do
    local c = string.byte(s, i)
    local cp, extra
    if c < 0x80 then cp, extra = c, 0
    elseif c >= 0xC2 and c <= 0xDF then cp, extra = c - 0xC0, 1
    elseif c >= 0xE0 and c <= 0xEF then cp, extra = c - 0xE0, 2
    elseif c >= 0xF0 and c <= 0xF4 then cp, extra = c - 0xF0, 3
    else return nil end
    if i + extra > n then return nil end
    for k = 1, extra do
      local b = string.byte(s, i + k)
      if not b or b < 0x80 or b > 0xBF then return nil end
      cp = cp * 64 + (b - 0x80)
    end
    cps[#cps + 1] = cp
    i = i + extra + 1
  end
  return cps
end

local function fixMojibake(s)
  if type(s) ~= "string" or s == "" then return s end
  local cps = utf8Codes(s)
  if not cps then return s end
  local hasHigh, allLatin = false, true
  for _, cp in ipairs(cps) do
    if cp > 0xFF then allLatin = false; break end
    if cp >= 0x80 then hasHigh = true end
  end
  if not (allLatin and hasHigh) then return s end
  local out = {}
  for _, cp in ipairs(cps) do out[#out + 1] = string.char(cp) end
  local candidate = table.concat(out)
  if utf8Codes(candidate) then return candidate end
  return s
end

local function jsonEscape(s)
  s = tostring(s)
  s = s:gsub("\\", "\\\\"):gsub('"', '\\"'):gsub("\n", "\\n"):gsub("\r", "\\r"):gsub("\t", "\\t")
  s = s:gsub("%c", function(c) return string.format("\\u%04x", string.byte(c)) end)
  return s
end

local function JsonEncode(v)
  local ok, res = pcall(C4.JsonEncode, C4, v)
  if ok and type(res) == "string" and res ~= "" then return res end
  local t = type(v)
  if t == "table" then
    local n = 0
    for _ in pairs(v) do n = n + 1 end
    if #v == n then
      local out = {}
      for i = 1, #v do out[#out + 1] = JsonEncode(v[i]) end
      return "[" .. table.concat(out, ",") .. "]"
    end
    local out = {}
    for k, val in pairs(v) do out[#out + 1] = '"' .. jsonEscape(tostring(k)) .. '":' .. JsonEncode(val) end
    return "{" .. table.concat(out, ",") .. "}"
  elseif t == "number" or t == "boolean" then
    return tostring(v)
  elseif v == nil then
    return "null"
  end
  return '"' .. jsonEscape(v) .. '"'
end

local function isHttp(u)
  return type(u) == "string" and u:match("^https?://") ~= nil
end

local function IconURL(kind, size)
  return "controller://driver/" .. DRIVER .. "/icons/" .. kind .. "/" .. kind .. "_" .. size .. ".png"
end

-- Constant globe artwork: built once, shared (never mutated)
local DEVICE_IMAGE_LIST = {}
for _, s in ipairs(ICON_SIZES) do
  DEVICE_IMAGE_LIST[#DEVICE_IMAGE_LIST + 1] =
    '<image_list width="' .. s .. '" height="' .. s .. '">' .. IconURL("device", s) .. '</image_list>'
end
local DEVICE_FAVORITE_IMAGES = {}
for _, s in ipairs(ICON_SIZES) do
  DEVICE_FAVORITE_IMAGES[#DEVICE_FAVORITE_IMAGES + 1] =
    '<ImageUrl width="' .. s .. '" height="' .. s .. '">' .. IconURL("device", s) .. '</ImageUrl>'
end
DEVICE_FAVORITE_IMAGES = table.concat(DEVICE_FAVORITE_IMAGES)

local function imageTag(tag, url, size)
  return '<' .. tag .. ' width="' .. size .. '" height="' .. size .. '">' .. XMLEncode(url) .. '</' .. tag .. '>'
end

local function MakeImageList(url)
  if isHttp(url) then return { imageTag("image_list", url, 600) } end
  if type(url) == "string" and url:match("^controller://") then return { imageTag("image_list", url, 300) } end
  return DEVICE_IMAGE_LIST
end

local function FavoriteImages(url)
  if isHttp(url) then return imageTag("ImageUrl", url, 600) end
  return DEVICE_FAVORITE_IMAGES
end

local function pickImage(...)
  for i = 1, select("#", ...) do
    local v = select(i, ...)
    if type(v) == "string" and v ~= "" and (v:match("^https?://") or v:match("^controller://")) then return v end
  end
  return nil
end

local function MakeList(items)
  local l = {}
  for _, it in ipairs(items or {}) do l[#l + 1] = XMLTag("item", it) end
  return { List = table.concat(l) }
end

local function DataReceived(idBinding, navId, seq, args)
  local data = ""
  if type(args) == "table" then data = XMLTag(nil, args, false, false)
  elseif type(args) == "string" then data = args
  else data = tostring(args or "") end
  C4:SendToProxy(idBinding, "DATA_RECEIVED", { NAVID = navId, SEQ = seq, DATA = data })
end

local function SendEvent(navId, name, argsTable, rooms)
  local t = { NAVID = navId, NAME = name, EVTARGS = XMLTag(nil, argsTable) }
  if rooms then t.ROOMS = rooms end
  C4:SendToProxy(PROXY, "SEND_EVENT", t, "COMMAND")
end

local function lastSegment(u)
  if not u then return nil end
  return string.match(u, "([^/]+)$")
end

local function hostOf(u)
  local h = string.match(u or "", "^[hH][tT][tT][pP][sS]?://([^/:?#]+)")
  if h then h = string.gsub(h, "^[wW][wW][wW]%.", "") end
  return h or u
end

local function urlEncode(s)
  return (string.gsub(tostring(s), "([^%w%-%_%.%~])", function(c)
    return string.format("%%%02X", string.byte(c))
  end))
end

local function streamUrlOf(id)
  return API .. "/ara/content/listen/" .. tostring(id) .. "/channel.mp3"
end

local function normName(s)
  s = string.lower(tostring(s or ""))
  s = s:gsub("[^%w]+", " ")
  s = s:gsub("^%s+", ""):gsub("%s+$", "")
  return s
end

local function sameName(x, y)
  local nx, ny = normName(x), normName(y)
  return nx ~= "" and nx == ny
end

local function myStations()
  PersistData = PersistData or {}
  PersistData.MyStations = PersistData.MyStations or {}
  return PersistData.MyStations
end

local function favorites()
  PersistData = PersistData or {}
  PersistData.Favorites = PersistData.Favorites or {}
  return PersistData.Favorites
end

local function recent()
  PersistData = PersistData or {}
  PersistData.Recent = PersistData.Recent or {}
  return PersistData.Recent
end

local function searchHistory()
  PersistData = PersistData or {}
  PersistData.SearchHistory = PersistData.SearchHistory or {}
  return PersistData.SearchHistory
end

local function lastStations()
  PersistData = PersistData or {}
  PersistData.LastStation = PersistData.LastStation or {}
  return PersistData.LastStation
end

local function SetCounts()
  SetVar("MyStationCount", #myStations(), "NUMBER")
  local n = 0
  for _ in pairs(favorites()) do n = n + 1 end
  SetVar("FavoriteCount", n, "NUMBER")
  SetVar("PlacesCount", Places and #Places or 0, "NUMBER")
end

local function nextStationId()
  local max = 0
  for _, s in ipairs(myStations()) do
    local n = tonumber(string.match(tostring(s.id), "^c(%d+)$"))
    if n and n > max then max = n end
  end
  return "c" .. tostring(max + 1)
end

local function isFav(url)
  return type(url) == "string" and url ~= "" and favorites()[url] ~= nil
end

local function favTitle(title, url)
  return (isFav(url) and "♥ " or "") .. tostring(title or "")
end

local function toggleFav(url, title, image, id)
  if type(url) ~= "string" or url == "" then return end
  local f = favorites()
  if f[url] then
    f[url] = nil
    dbg("favorite removed:", title)
  else
    f[url] = { title = title or hostOf(url), image = image, id = id, when = os.time() }
    dbg("favorite added:", title)
  end
  SetCounts()
end

local function pushRecent(it)
  if not it or type(it.url) ~= "string" or it.url == "" then return end
  local r = recent()
  for i = #r, 1, -1 do if r[i].url == it.url then table.remove(r, i) end end
  table.insert(r, 1, { id = it.id, title = it.title, url = it.url, image = it.image, when = os.time() })
  while #r > RECENT_MAX do table.remove(r) end
end

local function pushSearch(q)
  if type(q) ~= "string" or q == "" then return end
  if string.match(q, "^[hH][tT][tT][pP][sS]?://") then return end
  local h = searchHistory()
  for i = #h, 1, -1 do if normName(h[i].text) == normName(q) then table.remove(h, i) end end
  table.insert(h, 1, { text = q, when = os.time() })
  while #h > SEARCH_MAX do table.remove(h) end
end

local function decodeJson(str)
  if not str or str == "" then return nil end
  local ok, res = pcall(C4.JsonDecode, C4, str)
  if ok and type(res) == "table" then return res end
  return nil
end

local function isAux(handler)
  return handler == "LogoResponse" or handler == "TrackArtResponse"
end

-- Single request entry point. Background requests never post lists to a navigator.
local function bgGet(url, handler, args, raw, navId, seq)
  local t = C4:urlGet(url, { ["User-Agent"] = UA }, false)
  if t and t ~= 0 then
    Tickets[t] = { navId = navId, seq = seq, handler = handler, args = args, url = url, raw = raw }
    return true
  end
  dbg("request could not start:", url)
  if isAux(handler) then setTrackError("request could not start: " .. hostOf(url))
  else setError("request could not start: " .. hostOf(url)) end
  return false
end

local function urlGet(url, navId, seq, handler, args)
  if not bgGet(url, handler, args, false, navId, seq) then
    DataReceived(PROXY, navId, seq, MakeList({}))
  end
end

function ReceivedAsync(ticket, data, code, headers)
  local t = Tickets[ticket]; Tickets[ticket] = nil
  if not t then return end
  dbg("HTTP", code, t.url)
  local h = _G[t.handler]
  if not h then return end
  if code ~= 200 then
    if isAux(t.handler) then setTrackError("HTTP " .. tostring(code) .. " " .. hostOf(t.url))
    else setError("HTTP " .. tostring(code) .. " " .. hostOf(t.url)) end
  elseif not isAux(t.handler) then
    setError("")
  end
  if t.raw then h(t.navId, t.seq, data, code, t.args); return end
  local json = decodeJson(data or "")
  if not json then
    if isAux(t.handler) then h(t.navId, t.seq, nil, t.args, code); return end
    dbg("JSON decode failed")
    if t.navId then DataReceived(PROXY, t.navId, t.seq, MakeList({})) end
    return
  end
  h(t.navId, t.seq, json, t.args, code)
end

local function isPlaylist(u)
  local p = string.lower(string.match(u or "", "^[^?#]*") or "")
  return (p:match("%.m3u8?$") ~= nil) or (p:match("%.pls$") ~= nil)
end

local function parsePlaylist(text)
  if not text then return nil end
  for line in string.gmatch(text, "[^\r\n]+") do
    local t = string.gsub(line, "^%s+", "")
    t = string.gsub(t, "%s+$", "")
    local f = string.match(t, "^[Ff]ile%d+%s*=%s*(.+)$")
    if f and string.match(f, "^[hH][tT][tT][pP]") then return f end
    if string.match(t, "^[hH][tT][tT][pP][sS]?://") then return t end
  end
  return nil
end

local function isStationIdent(it, tt, a)
  if not it then return false end
  if sameName(tt, it.title) then return true end
  if a and sameName(a, it.title) then return true end
  return false
end

local function logoCache()
  PersistData = PersistData or {}
  PersistData.Logos = PersistData.Logos or {}
  return PersistData.Logos
end

local function trackArtCache()
  PersistData = PersistData or {}
  PersistData.TrackArt = PersistData.TrackArt or {}
  return PersistData.TrackArt
end

local function cacheGet(tbl, key, posTTL)
  local c = tbl[key]
  if type(c) ~= "table" then return nil end
  local ttl = (type(c.url) == "string" and c.url ~= "") and posTTL or NEG_TTL
  if (os.time() - (c.when or 0)) >= ttl then return nil end
  c.used = os.time()
  return c
end

local function pruneCache(tbl, max)
  local n, list = 0, {}
  for k, v in pairs(tbl) do
    n = n + 1
    list[#list + 1] = { k = k, used = (type(v) == "table" and (v.used or v.when)) or 0 }
  end
  if n <= max then return end
  table.sort(list, function(a, b) return a.used < b.used end)
  local remove = n - math.floor(max * 0.8)
  for i = 1, remove do tbl[list[i].k] = nil end
  dbg("cache pruned:", remove, "entries")
end

local function maybePrune()
  if os.time() - LastPrune < 300 then return end
  LastPrune = os.time()
  pruneCache(logoCache(), LOGO_MAX)
  pruneCache(trackArtCache(), ART_MAX)
end

local function looksImage(u)
  if not isHttp(u) then return false end
  local p = string.lower(u:match("^[^?#]*") or "")
  return (p:match("%.png$") or p:match("%.jpe?g$") or p:match("%.gif$")
    or p:match("%.webp$") or p:match("%.ico$") or p:match("%.svg$")) ~= nil
end

-- One parse per MEDIA_INFO payload
local function parseMediaInfo(xml)
  local out = {}
  if type(xml) ~= "string" or xml == "" then return out end
  local ok, parsed = pcall(C4.ParseXml, C4, xml)
  if ok and parsed and parsed.ChildNodes then
    for _, v in pairs(parsed.ChildNodes) do
      local n = v.Name or (v.Attributes and v.Attributes.name)
      if n then out[n] = v.Value end
    end
  end
  return out
end

local function junkTitle(t)
  if type(t) ~= "string" or t == "" then return true end
  if t:match("^%s*{") then return true end
  if t == "RadioGarden" or t == "Radio Garden" then return true end
  return false
end

local function splitTrack(t)
  local a, s = string.match(tostring(t or ""), "^(.-)%s+%-+%s+(.+)$")
  if a and s and a ~= "" and s ~= "" then return a, s end
  return nil, t
end

local function trackKeyOf(a, s)
  return normName(a) .. "|" .. normName(s)
end

local function UpdateMediaInfo(roomId)
  local it = RoomStation[roomId]
  if not it then return end
  local title = it.trackSong or it.trackTitle or it.title
  local artist = it.trackArtist or it.subtitle or "Radio Garden"
  C4:SendToProxy(PROXY, "UPDATE_MEDIA_INFO", {
    TITLE = title, ARTIST = artist, ALBUM = it.title,
    IMAGEURL = it.trackImage or it.image or DEVICE_ART, GENRE = "Radio",
    LINE1 = title, LINE2 = artist,
    ROOMID = roomId, QUEUEID = RoomQueue[roomId],
    MEDIATYPE = "secondary", MERGE = "False",
  }, "COMMAND", true)
  SetRoomVars(roomId)
  if roomId == LastPlayRoom then SetGlobalVars(roomId) end
end

-- force=true when a navigator explicitly asks (GetQueue/GetDashboard)
local function UpdateRoom(roomId, force)
  if not roomId then return end
  local it = RoomStation[roomId]
  local q = RoomQueue[roomId]
  local playing = (q ~= nil and Queues[q] ~= nil and Queues[q].state == "PLAY")
  local ctx = RoomContext[roomId]
  local canSkip = (ctx ~= nil and #ctx.items > 1)
  local title, sub, img = "", "", nil
  if it then
    title = it.trackTitle or it.title or ""
    sub = it.subtitle or ""
    if it.trackArtist and it.trackSong then sub = it.trackArtist .. " — " .. it.trackSong end
    img = it.trackImage or it.image
  end
  local sig = table.concat({ title, sub, tostring(img), tostring(it and it.url),
    tostring(q), tostring(playing), tostring(canSkip) }, "|")
  if not force and LastRoomSig[roomId] == sig then return end
  LastRoomSig[roomId] = sig
  local list = ""
  if it then
    list = XMLTag("item", { id = it.id or it.url, itemType = "custom",
      title = title, subtitle = sub, image_list = MakeImageList(img) })
  end
  SendEvent(nil, "QueueChanged", { List = { "<List>" .. list .. "</List>" }, NowPlayingIndex = 0 }, roomId)
  local items
  if playing then items = canSkip and "SkipRev Pause Stop SkipFwd" or "Pause Stop"
  else items = canSkip and "SkipRev Play SkipFwd" or "Play" end
  SendEvent(nil, "DashboardChanged", { Items = items, QueueId = q }, roomId)
  SetRoomVars(roomId)
  if roomId == LastPlayRoom then SetGlobalVars(roomId) end
end

local function BindQueue(qId, roomId)
  if not qId or not roomId then return end
  RoomQueue[roomId] = qId
  Queues[qId] = Queues[qId] or { rooms = {} }
  Queues[qId].rooms[roomId] = true
  Queues[qId].state = Queues[qId].state or "PLAY"
end

local function roomFromParams(t)
  local r = tonumber(t.ROOM_ID or t.ROOMID)
  if r then return r end
  return tonumber(string.match(tostring(t.ROOMS or ""), "%d+"))
end

local function itemOf(id, title, url, image)
  return { id = id, title = title, url = url, image = image }
end

local function setContext(roomId, items, url)
  if not roomId or type(items) ~= "table" or #items == 0 then return end
  local idx = 1
  for i, it in ipairs(items) do if it.url == url then idx = i; break end end
  RoomContext[roomId] = { items = items, index = idx }
end

local function stationsContext()
  local items = {}
  for _, s in ipairs(myStations()) do items[#items + 1] = itemOf(s.id, s.name, s.url, s.image) end
  return items
end

local function contextForUrl(roomId, url, fallback)
  local items = stationsContext()
  for _, it in ipairs(items) do
    if it.url == url then setContext(roomId, items, url); return end
  end
  if LastChannelList then
    for _, it in ipairs(LastChannelList) do
      if it.url == url then setContext(roomId, LastChannelList, url); return end
    end
  end
  setContext(roomId, { fallback or itemOf(nil, hostOf(url), url, nil) }, url)
end

local function setChannelImage(id, url)
  if not id then return end
  if ChannelImage[id] == nil then ChannelImageN = ChannelImageN + 1 end
  ChannelImage[id] = url
  if ChannelImageN > CHANNEL_IMG_MAX then
    ChannelImage, ChannelImageN = {}, 0
    dbg("channel image cache reset")
  end
end

local function ApplyLogo(ctx, url)
  setChannelImage(ctx.id, url)
  if not ctx.url then return end
  for _, s in ipairs(myStations()) do if s.url == ctx.url then s.image = url end end
  local f = favorites()[ctx.url]
  if f then f.image = url end
  for roomId, it in pairs(RoomStation) do
    if it.url == ctx.url then
      it.image = url
      UpdateMediaInfo(roomId)
      UpdateRoom(roomId)
    end
  end
  for _, c in pairs(RoomContext) do
    for _, it in ipairs(c.items) do if it.url == ctx.url then it.image = url end end
  end
end

local function mirrorAvailable(idx)
  local until_ = MirrorDown[idx]
  return not (until_ and os.time() < until_)
end

local function firstAvailableMirror()
  for i = 1, #RB_HOSTS do if mirrorAvailable(i) then return i end end
  return nil
end

local function nextAvailableMirror(after)
  for i = after + 1, #RB_HOSTS do if mirrorAvailable(i) then return i end end
  return nil
end

local function logoRequest(name, key, ctx, idx)
  local url = "https://" .. RB_HOSTS[idx] .. "/json/stations/search?name=" .. urlEncode(name) .. "&limit=8&hidebroken=true"
  return bgGet(url, "LogoResponse", { name = name, key = key, ctx = ctx, hostIdx = idx })
end

local function LookupLogo(name, ctx)
  if Properties["Station Logos"] == "Off" then return end
  local key = normName(name)
  if key == "" then return end
  local c = cacheGet(logoCache(), key, LOGO_TTL)
  if c then
    if c.url ~= "" then ApplyLogo(ctx, c.url) end
    return
  end
  if LogoPending[key] then return end
  local idx = firstAvailableMirror()
  if not idx then
    dbg("logo lookup skipped: all radio-browser mirrors in cooldown")
    setTrackError("radio-browser mirrors in cooldown")
    return
  end
  LogoPending[key] = true
  if not logoRequest(name, key, ctx, idx) then
    LogoPending[key] = nil
    MirrorDown[idx] = os.time() + MIRROR_COOLDOWN
  end
end

function LogoResponse(navId, seq, json, args, code)
  if code == 0 or (type(code) == "number" and code >= 500) then
    MirrorDown[args.hostIdx] = os.time() + MIRROR_COOLDOWN
    dbg("mirror", RB_HOSTS[args.hostIdx], "down (HTTP", code, ") - cooldown", MIRROR_COOLDOWN)
    local nxt = nextAvailableMirror(args.hostIdx)
    if nxt and logoRequest(args.name, args.key, args.ctx, nxt) then return end
  end
  local best, bestScore = nil, 0
  if type(json) == "table" then
    local want = normName(args.name)
    for _, st in ipairs(json) do
      if type(st) == "table" and isHttp(st.favicon) then
        local score = 1
        if looksImage(st.favicon) then score = score + 2 end
        if normName(st.name) == want then score = score + 3 end
        if score > bestScore then best, bestScore = st.favicon, score end
      end
    end
  end
  LogoPending[args.key] = nil
  logoCache()[args.key] = { url = best or "", when = os.time(), used = os.time() }
  maybePrune()
  dbg("logo", args.name, "->", best)
  if best then
    setTrackError("")
    ApplyLogo(args.ctx, best)
  end
end

local function ApplyTrackArt(key, url)
  for roomId, it in pairs(RoomStation) do
    if it.trackKey == key then
      it.trackImage = url
      UpdateMediaInfo(roomId)
      UpdateRoom(roomId)
    end
  end
end

local function finishTrackArt(args, url)
  TrackPending[args.key] = nil
  trackArtCache()[args.key] = { url = url or "", when = os.time(), used = os.time() }
  maybePrune()
  dbg("track art", args.artist, "/", args.song, "->", url)
  if url then
    setTrackError("")
    ApplyTrackArt(args.key, url)
  end
end

local function mbIssue(args)
  MBLast = os.time()
  local u = "https://musicbrainz.org/ws/2/recording?query=artist:%22" .. urlEncode(args.artist) ..
    "%22%20AND%20recording:%22" .. urlEncode(args.song) .. "%22&fmt=json&limit=1"
  if not bgGet(u, "TrackArtResponse", { key = args.key, artist = args.artist, song = args.song, stage = 3 }) then
    finishTrackArt(args, nil)
  end
end

local function RequestMB(args)
  if os.time() < MBBlockedUntil then
    dbg("MusicBrainz in cooldown - skipping")
    setTrackError("MusicBrainz rate-limited (cooldown)")
    finishTrackArt(args, nil)
    return
  end
  local wait = MB_MIN_GAP - (os.time() - MBLast)
  if wait > 0 then
    C4:SetTimer(math.floor(wait * 1000), function() mbIssue(args) end, false)
  else
    mbIssue(args)
  end
end

local function LookupTrackArt(artist, song)
  if Properties["Track Artwork"] == "Off" then return end
  if not artist or not song or artist == "" or song == "" then return end
  if normName(artist) == "unknown" then return end
  local key = trackKeyOf(artist, song)
  local c = cacheGet(trackArtCache(), key, ART_TTL)
  if c then
    if c.url ~= "" then ApplyTrackArt(key, c.url) end
    return
  end
  if TrackPending[key] then return end
  TrackPending[key] = true
  dbg("Track art lookup START:", artist, "-", song)
  local url = "https://itunes.apple.com/search?media=music&entity=song&limit=1&term=" .. urlEncode(artist .. " " .. song)
  if not bgGet(url, "TrackArtResponse", { key = key, artist = artist, song = song, stage = 1 }) then
    TrackPending[key] = nil
  end
end

function TrackArtResponse(navId, seq, json, args, code)
  local url = nil
  if args.stage == 1 then
    local r = (type(json) == "table" and type(json.results) == "table") and json.results[1] or nil
    if type(r) == "table" and isHttp(r.artworkUrl100) then
      url = string.gsub(r.artworkUrl100, "100x100", "600x600")
    end
    if not url then
      if not DeezerBlocked then
        dbg("iTunes: no art, trying Deezer...")
        local u2 = "https://api.deezer.com/search/track?limit=1&q=" ..
          urlEncode('artist:"' .. args.artist .. '" track:"' .. args.song .. '"')
        if bgGet(u2, "TrackArtResponse", { key = args.key, artist = args.artist, song = args.song, stage = 2 }) then
          return
        end
      end
      RequestMB(args)
      return
    end
  elseif args.stage == 2 then
    if code == 403 then
      DeezerBlocked = true
      dbg("Deezer 403 - disabling Deezer for this session")
    else
      local d = (type(json) == "table" and type(json.data) == "table") and json.data[1] or nil
      if type(d) == "table" and type(d.album) == "table" then
        url = d.album.cover_xl or d.album.cover_big or d.album.cover_medium
      end
    end
    if not url then
      RequestMB(args)
      return
    end
  elseif args.stage == 3 then
    if code == 503 or code == 429 then
      MBBlockedUntil = os.time() + MB_COOLDOWN
      dbg("MusicBrainz HTTP", code, "- cooldown", MB_COOLDOWN)
      setTrackError("MusicBrainz rate-limited (HTTP " .. tostring(code) .. ")")
    end
    local rec = (type(json) == "table" and type(json.recordings) == "table") and json.recordings[1] or nil
    if type(rec) == "table" and type(rec.releases) == "table" and type(rec.releases[1]) == "table" then
      local releaseId = rec.releases[1].id
      if releaseId then
        url = "http://coverartarchive.org/release/" .. releaseId .. "/front-250"
        dbg("MusicBrainz: found release", releaseId)
      end
    end
    if not url then dbg("MusicBrainz: no art found") end
  end
  finishTrackArt(args, url)
end

local function selfDeviceId()
  if SelfId then return SelfId end
  local ok, id = pcall(function() return C4:GetDeviceID() end)
  if ok and tonumber(id) then SelfId = tonumber(id); return SelfId end
  local ok2, px = pcall(function() return C4:GetProxyDevices() end)
  if ok2 then
    if type(px) == "table" then SelfId = next(px)
    elseif tonumber(px) then SelfId = tonumber(px) end
  end
  return SelfId
end

local function ReportRecentlyPlayed(roomId, it)
  if not it or not it.url then return end
  local ok, err = pcall(function()
    local agent = next(C4:GetDevicesByC4iName("recentlyplayed-agent.c4z") or {})
    if not agent then dbg("recently-played agent not present"); return end
    local did = selfDeviceId()
    local info = {
      driverId = did,
      info = {
        container = { id = it.url, itemType = "radiogarden", title = it.title, image = it.image or "", url = it.url },
        driverId = did,
      },
      rooms = roomId,
    }
    C4:SendToDevice(agent, "SetHistoryItem", { itemInfo = C4:Base64Encode(JsonEncode(info)) })
    dbg("recently-played reported:", it.title)
  end)
  if not ok then dbg("recently-played report failed:", err) end
end

local function cancelHistory(roomId)
  if HistoryTimers[roomId] then
    HistoryTimers[roomId]:Cancel()
    HistoryTimers[roomId] = nil
  end
end

local function ScheduleHistory(roomId)
  cancelHistory(roomId)
  local it = RoomStation[roomId]
  if not it then return end
  local secs = tonumber(Properties["History After Seconds"]) or 600
  if secs <= 0 then ReportRecentlyPlayed(roomId, it); return end
  HistoryTimers[roomId] = C4:SetTimer(secs * 1000, function()
    HistoryTimers[roomId] = nil
    local cur = RoomStation[roomId]
    local q = RoomQueue[roomId]
    if cur and cur.url == it.url and q and Queues[q] and Queues[q].state == "PLAY" then
      ReportRecentlyPlayed(roomId, cur)
    end
  end, false)
end

local function startPlayback(roomId, url, title, line2, queueInfo, image, id)
  if not roomId or not url then return end
  local prev = RoomStation[roomId]
  if prev and prev.url ~= url then RetryCount[roomId] = 0 end
  LastPlayRoom = roomId
  RoomStation[roomId] = { url = url, title = title, subtitle = line2, image = image, id = id or queueInfo or url }
  lastStations()[tostring(roomId)] = { url = url, title = title, image = image,
    id = id or queueInfo or url, subtitle = line2 }
  C4:SendToProxy(PROXY, "SELECT_INTERNET_RADIO", { ROOM_ID = roomId, STATION_URL = url, QUEUE_INFO = queueInfo or url }, "COMMAND")
  UpdateMediaInfo(roomId)
  UpdateRoom(roomId)
  pushRecent(RoomStation[roomId])
  ScheduleHistory(roomId)
  if not image then LookupLogo(title, { id = id, url = url }) end
end

local function playItem(roomId, it, line2)
  if not it or not it.url then return end
  startPlayback(roomId, it.url, it.title or hostOf(it.url), line2 or "Radio Garden", it.id or it.url, it.image, it.id)
end

local function Skip(roomId, step)
  local ctx = roomId and RoomContext[roomId]
  if not ctx or #ctx.items < 2 then
    dbg("skip: no list context in room", roomId)
    return
  end
  ctx.index = ((ctx.index - 1 + step) % #ctx.items) + 1
  local it = ctx.items[ctx.index]
  dbg("skip", step > 0 and "fwd" or "rev", "->", it.title)
  playItem(roomId, it, "Radio Garden")
end

local function lastForRoom(roomId)
  local it = roomId and RoomStation[roomId]
  if it and it.url then return it end
  local saved = lastStations()[tostring(roomId)]
  if saved and saved.url then return saved end
  local favs = {}
  for url, f in pairs(favorites()) do
    favs[#favs + 1] = { url = url, title = f.title or hostOf(url), image = f.image, id = f.id, subtitle = "Favorites" }
  end
  table.sort(favs, function(a, b) return tostring(a.title) < tostring(b.title) end)
  if favs[1] then return favs[1] end
  local s = myStations()[1]
  if s then return { url = s.url, title = s.name, image = s.image, id = s.id, subtitle = "My Stations" } end
  return nil
end

local function StreamFailed(roomId, reason)
  if not roomId then return end
  local it = RoomStation[roomId]
  setError("stream " .. tostring(reason) .. (it and (" (" .. it.title .. ")") or ""))
  if not it then return end
  if RetryTimer[roomId] then return end
  local n = RetryCount[roomId] or 0
  if n < MAX_RETRY then
    RetryCount[roomId] = n + 1
    dbg("stream failed (", reason, ") - retry", n + 1, "in", RETRY_DELAY / 1000, "s:", it.title)
    RetryTimer[roomId] = C4:SetTimer(RETRY_DELAY, function()
      RetryTimer[roomId] = nil
      local cur = RoomStation[roomId]
      if not cur then return end
      local q = RoomQueue[roomId]
      if q and Queues[q] and Queues[q].state == "PLAY" then return end
      startPlayback(roomId, cur.url, cur.title, cur.subtitle, cur.id, cur.image, cur.id)
    end, false)
  else
    dbg("stream failed permanently:", it.title)
    SendEvent(nil, "DriverNotification", { Id = "Warn", Title = "Stream failed",
      Message = "Cannot play '" .. it.title .. "'. The station may be offline." }, roomId)
  end
end

function ResolvePlaylistResponse(navId, seq, data, code, args)
  local real = parsePlaylist(data)
  if real then
    dbg("playlist resolved ->", real)
    contextForUrl(args.roomId, args.url, itemOf(args.id, args.title, args.url, args.image))
    startPlayback(args.roomId, real, args.title, "My Stations", args.url, args.image, args.id)
  else
    dbg("playlist could not be resolved (HTTP", code, ")")
    setError("playlist unreadable (HTTP " .. tostring(code) .. ")")
    if navId then
      SendEvent(navId, "DriverNotification", { Id = "Warn", Title = "Stream warning",
        Message = "Saved, but the playlist could not be read or contains no playable stream." })
    end
  end
end

local function buildCountries()
  local seen, list = {}, {}
  for _, p in ipairs(Places or {}) do
    local c = p.country
    if c and not seen[c] then
      seen[c] = true
      list[#list + 1] = { id = c, itemType = "country", title = c, default_action = "Open", isLink = "true" }
    end
  end
  table.sort(list, function(a, b) return a.title < b.title end)
  table.insert(list, 1, { id = "mystations", itemType = "mystations", title = "My Stations", subtitle = "Your saved streams",
    default_action = "Open", isLink = "true", image_list = MakeImageList(nil) })
  return list
end

-- Keep only the fields we actually use (big RAM saving on ~13k entries)
local function placesLoaded(json)
  local src = (json.data and json.data.list) or {}
  local list = {}
  for i = 1, #src do
    local p = src[i]
    if type(p) == "table" then
      list[#list + 1] = { id = p.id, title = p.title, country = p.country, size = p.size }
    end
  end
  Places = list
  C4:UpdateProperty("Places Loaded", tostring(#Places))
  C4:UpdateProperty("Last Update", os.date("%d.%m.%Y %H:%M"))
  setError("")
  SetCounts()
  dbg("places loaded:", #Places)
end

function PlacesResponse(navId, seq, json, args)
  placesLoaded(json)
  DataReceived(PROXY, navId, seq, MakeList(buildCountries()))
end

function PlacesRefreshResponse(navId, seq, json, args)
  placesLoaded(json)
end

local function RefreshPlaces()
  bgGet(API .. "/ara/content/places", "PlacesRefreshResponse", {})
end

local function CitiesFor(country)
  local list = {}
  for _, p in ipairs(Places or {}) do
    if p.country == country then
      list[#list + 1] = { id = p.id, itemType = "place", title = p.title,
        subtitle = tostring(p.size or "") .. " stations", default_action = "Open", isLink = "true" }
    end
  end
  table.sort(list, function(a, b) return a.title < b.title end)
  return list
end

local function favsFirst(rows)
  local favs, rest = {}, {}
  for _, r in ipairs(rows) do
    if r.is_favorite == "true" then favs[#favs + 1] = r else rest[#rest + 1] = r end
  end
  local out = {}
  for _, r in ipairs(favs) do out[#out + 1] = r end
  for _, r in ipairs(rest) do out[#out + 1] = r end
  return out
end

-- Shared row builders
local function channelRow(id, title, subtitle, url, img)
  return { id = id, itemType = "channel", title = favTitle(title, url), subtitle = subtitle,
    default_action = "PlayStation", actions_list = "ToggleFavorite FavoriteToRoom SaveUrl",
    url = url, image = img, image_list = MakeImageList(img),
    is_favorite = isFav(url) and "true" or "false" }
end

local function stationRow(id, title, url, image, actions, subtitle)
  return { id = id or url, itemType = "custom", title = favTitle(title, url), subtitle = subtitle or url,
    default_action = "PlayCustom", url = url, image = image, image_list = MakeImageList(image),
    is_favorite = isFav(url) and "true" or "false", actions_list = actions }
end

local function hitInfo(h)
  local s = h._source or {}
  local p = s.page or s
  local id = lastSegment(p.url)
  if not id then return nil end
  local img = pickImage(p.image, p.logo, p.photo, p.cover, p.imageUrl, p.image_url, s.image) or ChannelImage[id]
  return id, (s.type or p.type), p.title, p.subtitle, streamUrlOf(id), img
end

function ChannelsResponse(navId, seq, json, args)
  local rows, ctx = {}, {}
  local content = json.data and json.data.content
  if content and content[1] and content[1].items then
    for _, ch in ipairs(content[1].items) do
      local p = ch.page or ch
      local id = lastSegment(p.url or p.href)
      if id and (p.type == nil or p.type == "channel") then
        local img = pickImage(p.image, p.logo, p.photo, p.cover, p.imageUrl, p.image_url, ch.image) or ChannelImage[id]
        local title = p.title or ch.title
        local url = streamUrlOf(id)
        rows[#rows + 1] = channelRow(id, title, p.subtitle, url, img)
        ctx[#ctx + 1] = itemOf(id, title, url, img)
      end
    end
  end
  LastChannelList = ctx
  dbg("channels:", #rows)
  DataReceived(PROXY, navId, seq, MakeList(favsFirst(rows)))
end

function SearchResponse(navId, seq, json, args)
  local rows, ctx = {}, {}
  local hits = json.hits and json.hits.hits or {}
  for _, h in ipairs(hits) do
    local id, kind, title, subtitle, url, img = hitInfo(h)
    if id and kind == "channel" then
      rows[#rows + 1] = channelRow(id, title, subtitle, url, img)
      ctx[#ctx + 1] = itemOf(id, title, url, img)
    elseif id and kind == "place" then
      rows[#rows + 1] = { id = id, itemType = "place", title = title, subtitle = subtitle,
        default_action = "Open", isLink = "true" }
    end
  end
  if #ctx > 0 then LastChannelList = ctx end
  dbg("search hits:", #rows)
  DataReceived(PROXY, navId, seq, MakeList(favsFirst(rows)))
end

function PlaySearchResponse(navId, seq, json, args)
  local hits = (type(json) == "table" and type(json.hits) == "table" and json.hits.hits) or {}
  for _, h in ipairs(hits) do
    local id, kind, title, _, url, img = hitInfo(h)
    if id and kind == "channel" then
      dbg("PLAY_STATION via search:", title, "room", args.roomId)
      contextForUrl(args.roomId, url, itemOf(id, title, url, img))
      startPlayback(args.roomId, url, title, "Radio Garden", id, img, id)
      return
    end
  end
  dbg("PLAY_STATION: no channel found for", args.query)
  setError("station not found: " .. tostring(args.query))
end

local CMD = {}

function CMD.Browse(navId, seq, args, roomId)
  local id, it = args.id, args.itemType
  if not id then
    if Places then DataReceived(PROXY, navId, seq, MakeList(buildCountries()))
    else urlGet(API .. "/ara/content/places", navId, seq, "PlacesResponse", args) end
  elseif it == "country" then
    DataReceived(PROXY, navId, seq, MakeList(CitiesFor(id)))
  elseif it == "place" then
    urlGet(API .. "/ara/content/page/" .. id .. "/channels", navId, seq, "ChannelsResponse", args)
  else
    DataReceived(PROXY, navId, seq, MakeList({}))
  end
end

function CMD.Search(navId, seq, args, roomId)
  local q = args.search or ""
  q = string.gsub(q, "^%s+", "")
  q = string.gsub(q, "%s+$", "")
  if q == "" then
    DataReceived(PROXY, navId, seq, MakeList({
      { title = "Search Radio Garden", isHeader = "true" },
      { title = "Use the magnifier button to search", subtitle = "Station name, city or country — or paste a stream URL", isHeader = "true" },
    }))
    return
  end
  if string.match(q, "^[hH][tT][tT][pP][sS]?://") then
    dbg("search-paste URL:", q)
    local list = {
      { id = q, itemType = "custom", title = "Play this URL", subtitle = q, default_action = "PlayCustom",
        url = q, actions_list = "ToggleFavorite FavoriteToRoom", image_list = MakeImageList(nil),
        is_favorite = isFav(q) and "true" or "false" },
      { id = q, itemType = "saveurl", title = "Save to My Stations", subtitle = hostOf(q),
        default_action = "SaveUrl", url = q, image_list = MakeImageList(nil) },
    }
    DataReceived(PROXY, navId, seq, MakeList(list))
    return
  end
  pushSearch(q)
  urlGet(API .. "/search?q=" .. urlEncode(q), navId, seq, "SearchResponse", args)
end

function CMD.GetSearchHistory(navId, seq, args, roomId)
  local list = {}
  for _, h in ipairs(searchHistory()) do
    list[#list + 1] = { id = h.text, text = h.text, title = h.text, candelete = "true" }
  end
  DataReceived(PROXY, navId, seq, MakeList(list))
end

function CMD.DeleteSearchHistory(navId, seq, args, roomId)
  local id = args.id
  local h = searchHistory()
  for i = #h, 1, -1 do
    if h[i].text == id or tostring(i) == tostring(id) then table.remove(h, i) end
  end
  dbg("search history deleted:", id)
  DataReceived(PROXY, navId, seq, "")
end

function CMD.Open(navId, seq, args, roomId)
  local it = args.itemType
  if it == "mystations" then
    DataReceived(PROXY, navId, seq, "<NextScreen>MyStations</NextScreen>")
  elseif it == "manage" then
    DataReceived(PROXY, navId, seq, "<NextScreen>ManageStationsList</NextScreen>")
  elseif it == "favorites" then
    DataReceived(PROXY, navId, seq, "<NextScreen>FavoritesList</NextScreen>")
  elseif it == "recent" then
    DataReceived(PROXY, navId, seq, "<NextScreen>RecentList</NextScreen>")
  elseif it == "addstation" then
    gEditingStationId = nil
    C4:UpdateProperty("StationName", "")
    C4:UpdateProperty("StationUrl", "")
    DataReceived(PROXY, navId, seq, "<NextScreen>AddStation</NextScreen>")
  else
    DataReceived(PROXY, navId, seq, "<NextScreen>Browse</NextScreen>")
  end
end

function CMD.GetMyStations(navId, seq, args, roomId)
  local list = {
    { title = "Saved stations", isHeader = "true" },
    { id = "savenow", itemType = "savenow", title = "Save Now Playing to My Stations",
      subtitle = "Adds the station currently playing", default_action = "SaveCurrent" },
    { id = "favorites", itemType = "favorites", title = "Favorites…", subtitle = "Stations marked with ♥",
      default_action = "Open", isLink = "true", image_list = MakeImageList(nil) },
    { id = "recent", itemType = "recent", title = "Recently Played…", subtitle = "Last " .. RECENT_MAX .. " stations",
      default_action = "Open", isLink = "true", image_list = MakeImageList(nil) },
    { id = "manage", itemType = "manage", title = "Manage Stations…", subtitle = "Edit or remove saved stations",
      default_action = "Open", image_list = MakeImageList("controller://driver/" .. DRIVER .. "/icons/tool_manage_140.png") },
    { id = "addstation", itemType = "addstation", title = "Add Station…", subtitle = "Enter a name and stream URL",
      default_action = "Open", image_list = MakeImageList("controller://driver/" .. DRIVER .. "/icons/tool_add_140.png") },
  }
  local rows = {}
  for _, s in ipairs(myStations()) do
    rows[#rows + 1] = stationRow(s.id, s.name, s.url, s.image, "ToggleFavorite EditStation DeleteStation FavoriteToRoom")
  end
  for _, r in ipairs(favsFirst(rows)) do list[#list + 1] = r end
  DataReceived(PROXY, navId, seq, MakeList(list))
end

function CMD.GetManageStations(navId, seq, args, roomId)
  local list = { { title = "Manage Stations", isHeader = "true" } }
  for _, s in ipairs(myStations()) do
    list[#list + 1] = { id = s.id, itemType = "custom", title = s.name, subtitle = s.url,
      actions_list = "EditStation DeleteStation", image_list = MakeImageList(s.image) }
  end
  DataReceived(PROXY, navId, seq, MakeList(list))
end

function CMD.GetFavorites(navId, seq, args, roomId)
  local list = { { title = "Favorites", isHeader = "true" } }
  local arr = {}
  for url, f in pairs(favorites()) do
    arr[#arr + 1] = { url = url, title = f.title or hostOf(url), image = f.image, id = f.id }
  end
  table.sort(arr, function(a, b) return tostring(a.title) < tostring(b.title) end)
  if #arr == 0 then
    list[#list + 1] = { title = "No favorites yet", subtitle = "Use 'Add to Favorites' on any station", isHeader = "true" }
  end
  for _, f in ipairs(arr) do
    list[#list + 1] = stationRow(f.id, f.title, f.url, f.image, "ToggleFavorite FavoriteToRoom SaveUrl", hostOf(f.url))
  end
  DataReceived(PROXY, navId, seq, MakeList(list))
end

function CMD.GetRecent(navId, seq, args, roomId)
  local list = { { title = "Recently Played", isHeader = "true" } }
  local r = recent()
  if #r == 0 then
    list[#list + 1] = { title = "Nothing yet", subtitle = "Play a station first", isHeader = "true" }
  else
    list[#list + 1] = { id = "clearrecent", itemType = "clearrecent", title = "Clear history", default_action = "ClearRecent" }
  end
  for _, h in ipairs(r) do
    list[#list + 1] = stationRow(h.id, h.title, h.url, h.image, "ToggleFavorite FavoriteToRoom SaveUrl",
      os.date("%d.%m %H:%M", h.when or os.time()))
  end
  DataReceived(PROXY, navId, seq, MakeList(list))
end

function CMD.ClearRecent(navId, seq, args, roomId)
  PersistData.Recent = {}
  dbg("recently played cleared")
  DataReceived(PROXY, navId, seq, "<RefreshScreen>true</RefreshScreen>")
end

function CMD.ToggleFavorite(navId, seq, args, roomId)
  toggleFav(args.url, args.title, args.image, args.id)
  DataReceived(PROXY, navId, seq, "<RefreshScreen>true</RefreshScreen>")
end

function CMD.GetAddStation(navId, seq, args, roomId)
  DataReceived(PROXY, navId, seq, XMLTag("Settings", {
    StationName = Properties["StationName"] or "",
    StationUrl = Properties["StationUrl"] or "",
  }))
end

function CMD.GetEditStation(navId, seq, args, roomId)
  DataReceived(PROXY, navId, seq, XMLTag("Settings", {
    StationName = Properties["StationName"] or "",
    StationUrl = Properties["StationUrl"] or "",
  }))
end

function CMD.SettingChanged(navId, seq, args, roomId)
  local pn = args.PropertyName
  if pn == "StationName" or pn == "StationUrl" then
    C4:UpdateProperty(pn, args.Value or "")
    dbg("SettingChanged", pn, "=", args.Value)
  end
  DataReceived(PROXY, navId, seq, "")
end

function CMD.AddStation(navId, seq, args, roomId)
  local name = Properties["StationName"] or ""
  local url = Properties["StationUrl"] or ""
  if url == "" then dbg("AddStation: empty URL"); DataReceived(PROXY, navId, seq, ""); return end
  if name == "" then name = url end
  table.insert(myStations(), { id = nextStationId(), name = name, url = url })
  dbg("saved station:", name)
  SetCounts()
  LookupLogo(name, { url = url })
  C4:UpdateProperty("StationName", "")
  C4:UpdateProperty("StationUrl", "")
  DataReceived(PROXY, navId, seq, "<NextScreen>MyStations</NextScreen>")
end

function CMD.EditStation(navId, seq, args, roomId)
  local id = args.id
  gEditingStationId = id
  dbg("EditStation requested id=", id)
  for _, s in ipairs(myStations()) do
    if s.id == id then
      C4:UpdateProperty("StationName", s.name or "")
      C4:UpdateProperty("StationUrl", s.url or "")
      break
    end
  end
  DataReceived(PROXY, navId, seq, "<NextScreen>EditStation</NextScreen>")
end

function CMD.SaveEditedStation(navId, seq, args, roomId)
  local id = gEditingStationId
  local newName = Properties["StationName"] or ""
  local newUrl = Properties["StationUrl"] or ""
  if id and newUrl ~= "" then
    for _, s in ipairs(myStations()) do
      if s.id == id then
        s.name = (newName ~= "") and newName or newUrl
        s.url = newUrl
        dbg("SaveEditedStation: updated", s.name)
        break
      end
    end
  else
    dbg("SaveEditedStation: empty URL or missing ID")
  end
  C4:UpdateProperty("StationName", "")
  C4:UpdateProperty("StationUrl", "")
  gEditingStationId = nil
  DataReceived(PROXY, navId, seq, "<ReplaceScreen>ManageStationsList</ReplaceScreen>")
end

function CMD.SaveUrl(navId, seq, args, roomId)
  local url = args.url
  if not url or url == "" then dbg("SaveUrl: empty URL"); DataReceived(PROXY, navId, seq, ""); return end
  for _, s in ipairs(myStations()) do
    if s.url == url then
      dbg("SaveUrl: already saved")
      DataReceived(PROXY, navId, seq, "<NextScreen>MyStations</NextScreen>")
      return
    end
  end
  local name = string.gsub(tostring(args.title or hostOf(url)), "^♥%s*", "")
  table.insert(myStations(), { id = nextStationId(), name = name, url = url, image = args.image })
  dbg("SaveUrl: saved", name, "->", url)
  SetCounts()
  if not args.image then LookupLogo(name, { url = url }) end
  DataReceived(PROXY, navId, seq, "<RefreshScreen>true</RefreshScreen>")
end

function CMD.SaveCurrent(navId, seq, args, roomId)
  local lp = RoomStation[roomId or LastPlayRoom]
  local function notify(t, m)
    dbg("SaveCurrent:", t, "-", m)
    if navId then SendEvent(navId, "DriverNotification", { Id = "Saved", Title = t, Message = m }) end
  end
  local function done(xml) if navId then DataReceived(PROXY, navId, seq, xml or "") end end
  if not lp or not lp.url or lp.url == "" then
    notify("Nothing playing", "Play a station first, then save it.")
    done()
    return
  end
  for _, s in ipairs(myStations()) do
    if s.url == lp.url then
      notify("Already saved", "'" .. lp.title .. "' is already in My Stations.")
      done()
      return
    end
  end
  table.insert(myStations(), { id = nextStationId(), name = lp.title, url = lp.url, image = lp.image })
  SetCounts()
  if not lp.image then LookupLogo(lp.title, { url = lp.url }) end
  notify("Saved", "'" .. lp.title .. "' added to My Stations.")
  done("<NextScreen>MyStations</NextScreen>")
end

function CMD.SavedOk(navId, seq, args, roomId)
  DataReceived(PROXY, navId, seq, "")
end

function CMD.DeleteStation(navId, seq, args, roomId)
  gPendingDelete = args.id
  dbg("DeleteStation requested id=", args.id)
  SendEvent(navId, "DriverNotification", { Id = "ConfirmDelete", Title = "Delete station",
    Message = "Remove '" .. tostring(args.title or args.id) .. "' from My Stations?" })
  DataReceived(PROXY, navId, seq, "")
end

function CMD.ConfirmDelete(navId, seq, args, roomId)
  local id = gPendingDelete
  gPendingDelete = nil
  if id then
    local list = myStations()
    for i = #list, 1, -1 do
      if list[i].id == id then
        favorites()[list[i].url] = nil
        table.remove(list, i)
      end
    end
    dbg("ConfirmDelete removed id=", id)
    SetCounts()
    if gEditingStationId == id then
      gEditingStationId = nil
      C4:UpdateProperty("StationName", "")
      C4:UpdateProperty("StationUrl", "")
    end
  end
  DataReceived(PROXY, navId, seq, "<ReplaceScreen>ManageStationsList</ReplaceScreen>")
end

function CMD.CancelDelete(navId, seq, args, roomId)
  gPendingDelete = nil
  dbg("CancelDelete")
  DataReceived(PROXY, navId, seq, "")
end

function CMD.WarnOk(navId, seq, args, roomId)
  DataReceived(PROXY, navId, seq, "")
end

function CMD.FavoriteToRoom(navId, seq, args, roomId)
  local url = args.url
  local title = string.gsub(tostring(args.title or "Radio Garden"), "^♥%s*", "")
  local xml = "<FavoriteResponse><Title>" .. XMLEncode(title) .. "</Title>" ..
    FavoriteImages(args.image) ..
    "<Context><favoriteUrl>" .. XMLEncode(url or "") .. "</favoriteUrl>" ..
    "<favoriteTitle>" .. XMLEncode(title) .. "</favoriteTitle>" ..
    "<favoriteImage>" .. XMLEncode(args.image or "") .. "</favoriteImage></Context></FavoriteResponse>"
  dbg("FavoriteToRoom:", title)
  DataReceived(PROXY, navId, seq, xml)
end

function CMD.PlayFavorite(navId, seq, args, roomId)
  local url = args.url
  local title = args.title or "Favorite"
  if url and url ~= "" then
    dbg("PlayFavorite:", title, "->", url)
    contextForUrl(roomId, url, itemOf(args.id, title, url, args.image))
    startPlayback(roomId, url, title, "Favorites", url, args.image)
    DataReceived(PROXY, navId, seq, "<NextScreen>#nowplaying</NextScreen>")
  else
    dbg("PlayFavorite: missing URL for", title)
    DataReceived(PROXY, navId, seq, "")
  end
end

function CMD.PlayCustom(navId, seq, args, roomId)
  local url = args.url
  local title = string.gsub(tostring(args.title or "Custom station"), "^♥%s*", "")
  contextForUrl(roomId, url, itemOf(args.id, title, url, args.image))
  if isPlaylist(url) then
    dbg("PLAY custom (playlist)", title, "->", url)
    if navId then DataReceived(PROXY, navId, seq, "") end
    local ok = bgGet(url, "ResolvePlaylistResponse",
      { url = url, title = title, roomId = roomId, image = args.image, id = args.id }, true, navId, seq)
    if not ok and navId then
      SendEvent(navId, "DriverNotification", { Id = "Warn", Title = "Stream warning", Message = "Could not fetch the playlist URL." })
    end
    return
  end
  dbg("PLAY custom", title, "->", url, "room", roomId)
  startPlayback(roomId, url, title, "My Stations", args.id or url, args.image, args.id)
  if navId then DataReceived(PROXY, navId, seq, "<NextScreen>#nowplaying</NextScreen>") end
end

function CMD.PlayStation(navId, seq, args, roomId)
  local id = args.id
  local title = string.gsub(tostring(args.title or "Radio Garden"), "^♥%s*", "")
  local url = streamUrlOf(id)
  local found = false
  if LastChannelList then
    for _, it in ipairs(LastChannelList) do
      if it.url == url then found = true; break end
    end
  end
  if found then setContext(roomId, LastChannelList, url)
  else setContext(roomId, { itemOf(id, title, url, args.image) }, url) end
  dbg("PLAY", title, "->", url, "room", roomId)
  startPlayback(roomId, url, title, "Radio Garden", id, args.image, id)
  DataReceived(PROXY, navId, seq, "<NextScreen>#nowplaying</NextScreen>")
end

function CMD.GetQueue(navId, seq, args, roomId)
  if roomId then
    UpdateMediaInfo(roomId)
    UpdateRoom(roomId, true)
  end
  DataReceived(PROXY, navId, seq, "")
end

function CMD.GetDashboard(navId, seq, args, roomId)
  if roomId then UpdateRoom(roomId, true) end
  DataReceived(PROXY, navId, seq, "")
end

function CMD.PLAY(navId, seq, args, roomId)
  local q = roomId and RoomQueue[roomId]
  if q and Queues[q] and Queues[q].state == "PLAY" then
    dbg("PLAY ignored: already playing in room", roomId)
    if navId then DataReceived(PROXY, navId, seq, "") end
    return
  end
  local it = lastForRoom(roomId)
  if it and roomId then
    RetryCount[roomId] = 0
    dbg("RESUME room", roomId, "->", it.title)
    contextForUrl(roomId, it.url, itemOf(it.id, it.title, it.url, it.image))
    startPlayback(roomId, it.url, it.title, it.subtitle or "My Stations", it.id or it.url, it.image, it.id)
  else
    dbg("PLAY: nothing to resume in room", roomId)
  end
  if navId then DataReceived(PROXY, navId, seq, "") end
end

function CMD.SKIP_FWD(navId, seq, args, roomId)
  Skip(roomId, 1)
  if navId then DataReceived(PROXY, navId, seq, "") end
end

function CMD.SKIP_REV(navId, seq, args, roomId)
  Skip(roomId, -1)
  if navId then DataReceived(PROXY, navId, seq, "") end
end

-- Pause/Stop are performed by the OS at room level (Dashboard Type=ROOM). Never send STOP to proxy.
function CMD.PAUSE(navId, seq, args, roomId)
  dbg("PAUSE ack (room handles stop) room=", roomId)
  if navId then DataReceived(PROXY, navId, seq, "") end
end

function CMD.STOP(navId, seq, args, roomId)
  dbg("STOP ack (room handles stop) room=", roomId)
  if navId then DataReceived(PROXY, navId, seq, "") end
end

local function findStationLocal(wanted)
  wanted = tostring(wanted or "")
  if wanted == "" then return nil end
  if isHttp(wanted) then return { url = wanted, title = hostOf(wanted) } end
  local w = normName(wanted)
  for _, s in ipairs(myStations()) do
    if s.id == wanted or normName(s.name) == w then
      return { url = s.url, title = s.name, image = s.image, id = s.id, subtitle = "My Stations" }
    end
  end
  for url, f in pairs(favorites()) do
    if f.id == wanted or normName(f.title) == w then
      return { url = url, title = f.title, image = f.image, id = f.id, subtitle = "Favorites" }
    end
  end
  if LastChannelList then
    for _, it in ipairs(LastChannelList) do
      if it.id == wanted or normName(it.title) == w then return it end
    end
  end
  for _, s in ipairs(myStations()) do
    if string.find(normName(s.name), w, 1, true) then
      return { url = s.url, title = s.name, image = s.image, id = s.id, subtitle = "My Stations" }
    end
  end
  for url, f in pairs(favorites()) do
    if string.find(normName(f.title), w, 1, true) then
      return { url = url, title = f.title, image = f.image, id = f.id, subtitle = "Favorites" }
    end
  end
  if LastChannelList then
    for _, it in ipairs(LastChannelList) do
      if string.find(normName(it.title), w, 1, true) then return it end
    end
  end
  return nil
end

local function PrintStatus()
  print("[RG] ---- status (build " .. BUILD .. ") ----")
  print("[RG] places=" .. tostring(Places and #Places or 0) ..
    " mystations=" .. tostring(#myStations()) ..
    " recent=" .. tostring(#recent()) ..
    " searchhistory=" .. tostring(#searchHistory()))
  local nf = 0
  for _ in pairs(favorites()) do nf = nf + 1 end
  print("[RG] favorites=" .. nf .. " channelImages=" .. ChannelImageN .. " deezerBlocked=" .. tostring(DeezerBlocked))
  for roomId, it in pairs(RoomStation) do
    local q = RoomQueue[roomId]
    print("[RG] room " .. roomId .. ": " .. tostring(it.title) ..
      " queue=" .. tostring(q) .. " state=" .. tostring(q and Queues[q] and Queues[q].state) ..
      " track=" .. tostring(it.trackTitle) .. " url=" .. tostring(it.url))
  end
  for roomId, s in pairs(lastStations()) do
    print("[RG] last[" .. roomId .. "] = " .. tostring(s.title))
  end
  print("[RG] LastError=" .. tostring(CurError) .. " TrackError=" .. tostring(CurTrackError))
end

function ExecuteCommand(strCommand, tParams)
  tParams = tParams or {}
  local cmd = tostring(strCommand or "")
  if cmd == "LUA_ACTION" then cmd = tostring(tParams.ACTION or "") end
  cmd = string.gsub(cmd, "%s+", "")
  if cmd == "" then return end
  local roomId = tonumber(tParams.ROOM_ID or tParams.ROOMID or tParams.ROOM) or LastPlayRoom
  dbg("ExecuteCommand", cmd, "room=", roomId)

  if cmd == "PLAY_STATION" or cmd == "ALICE_PLAY" then
    local wanted = tParams.STATION or tParams.NAME or tParams.PARAM1
    if not roomId then dbg("PLAY_STATION: no room"); return end
    local st = findStationLocal(wanted)
    if st then
      contextForUrl(roomId, st.url, itemOf(st.id, st.title, st.url, st.image))
      startPlayback(roomId, st.url, st.title, st.subtitle or "My Stations", st.id or st.url, st.image, st.id)
    elseif wanted and tostring(wanted) ~= "" then
      bgGet(API .. "/search?q=" .. urlEncode(tostring(wanted)), "PlaySearchResponse",
        { roomId = roomId, query = wanted })
    else
      CMD.PLAY(nil, nil, {}, roomId)
    end
    return
  end

  if cmd == "PLAY_URL" then
    local url = tParams.URL or tParams.PARAM1
    if not roomId or not isHttp(url) then dbg("PLAY_URL: need ROOM_ID and an http URL"); return end
    CMD.PlayCustom(nil, nil, { url = url, title = tParams.TITLE or hostOf(url), id = tParams.ID, image = tParams.IMAGE }, roomId)
    return
  end

  if cmd == "PLAY_FAVORITE" then
    if not roomId then dbg("PLAY_FAVORITE: no room"); return end
    local st = findStationLocal(tParams.STATION or tParams.NAME)
    if not st then
      local arr = {}
      for url, f in pairs(favorites()) do arr[#arr + 1] = { url = url, title = f.title, image = f.image, id = f.id } end
      table.sort(arr, function(a, b) return tostring(a.title) < tostring(b.title) end)
      st = arr[1]
    end
    if st then
      contextForUrl(roomId, st.url, itemOf(st.id, st.title, st.url, st.image))
      startPlayback(roomId, st.url, st.title, "Favorites", st.id or st.url, st.image, st.id)
    else
      dbg("PLAY_FAVORITE: no favourites")
    end
    return
  end

  if cmd == "RESUME" or cmd == "PLAY_LAST" or cmd == "PLAY" then CMD.PLAY(nil, nil, {}, roomId); return end
  if cmd == "SKIP_FWD" then Skip(roomId, 1); return end
  if cmd == "SKIP_REV" then Skip(roomId, -1); return end
  if cmd == "STOP" then
    if roomId then pcall(function() C4:SendToDevice(roomId, "STOP", {}) end) end
    return
  end
  if cmd == "SAVE_CURRENT" then CMD.SaveCurrent(nil, nil, {}, roomId); return end
  if cmd == "REFRESH_PLACES" then RefreshPlaces(); return end
  if cmd == "PRINT_STATUS" then PrintStatus(); return end
  dbg("ExecuteCommand: unhandled", cmd)
end

function ReceivedFromProxy(idBinding, strCommand, tParams)
  tParams = tParams or {}
  local qId = tonumber(tParams.QUEUE_ID)
  local roomId0 = tonumber(tParams.ROOM_ID or tParams.ROOMID)

  -- Never react to room-level STOP/PAUSE echoes (prevents feedback loop)
  if (strCommand == "STOP" or strCommand == "PAUSE") and tParams.NAVID == nil then
    return
  end

  if strCommand == "PLAY_RECENT" then
    local ok, info = pcall(function() return decodeJson(C4:Base64Decode(tParams.info or "") or "") end)
    local c = nil
    if ok and type(info) == "table" then
      c = (type(info.info) == "table" and type(info.info.container) == "table") and info.info.container or info.container
    end
    local url = (type(c) == "table") and (c.url or c.id) or nil
    local rid = tonumber(string.match(tostring(tParams.rooms or tParams.ROOM_ID or tParams.ROOMID or ""), "%d+")) or roomId0 or LastPlayRoom
    if url and rid then
      local title = (type(c) == "table" and c.title) or hostOf(url)
      local item = itemOf(type(c) == "table" and c.id or nil, title, url, type(c) == "table" and c.image or nil)
      contextForUrl(rid, url, item)
      dbg("PLAY_RECENT:", title, "room", rid)
      playItem(rid, item, "Recently Played")
    else
      dbg("PLAY_RECENT: missing url or room")
    end
    return
  end

  if strCommand == "INTERNET_RADIO_SELECTED" or strCommand == "AUDIO_URL_SELECTED"
    or strCommand == "QUEUE_INFO_CHANGED" or strCommand == "QUEUE_MEDIA_INFO_UPDATED"
    or strCommand == "QUEUE_STREAM_STATUS_CHANGED" or strCommand == "QUEUE_STATE_CHANGED"
    or strCommand == "QUEUE_DELETED" then

    if strCommand == "QUEUE_MEDIA_INFO_UPDATED" then
      local mi = tParams.MEDIA_INFO
      -- Identical payloads arrive in bursts: skip parse + UI work entirely
      if qId and mi ~= nil and LastMediaInfo[qId] == mi then return end
      if qId then LastMediaInfo[qId] = mi end
      local info = parseMediaInfo(mi)
      local tt = fixMojibake(info.title)
      local img = nil
      if type(info.img) == "string" and info.img ~= "" then
        local ok, dec = pcall(C4.Base64Decode, C4, info.img)
        if ok and isHttp(dec) then img = dec end
      end
      dbg("QUEUE-EVT MEDIA_INFO q=", qId, "title=", tt, "img=", img)
      local roomId = roomFromParams(tParams)
      if not roomId and qId and Queues[qId] then roomId = next(Queues[qId].rooms) end
      if not roomId and qId and LastPlayRoom then roomId = LastPlayRoom end
      if qId and roomId then
        BindQueue(qId, roomId)
        local it = RoomStation[roomId]
        if it then
          if img then it.image = img end
          if junkTitle(tt) then
            it.trackTitle = nil
            LastArt[roomId] = 0
          else
            local a, s = splitTrack(tt)
            if isStationIdent(it, tt, a) then
              dbg("skip station-name lookup:", tt)
            else
              local oldKey = it.trackKey
              it.trackTitle = tt
              it.trackArtist = a
              it.trackSong = s
              it.trackKey = a and trackKeyOf(a, s) or nil
              if it.trackKey ~= oldKey then
                it.trackImage = nil
                if a then LookupTrackArt(a, s) end
              elseif it.trackKey and not it.trackImage then
                LookupTrackArt(a, s)
              end
            end
          end
        end
        local now = os.time()
        if (LastArt[roomId] or 0) + 5 <= now then
          LastArt[roomId] = now
          UpdateMediaInfo(roomId)
        end
        UpdateRoom(roomId)
      end
      return
    end

    if debugOn() then dbg("QUEUE-EVT", strCommand, dumpParams(tParams)) end
    if strCommand == "QUEUE_DELETED" then
      if qId then LastMediaInfo[qId] = nil end
      if qId and Queues[qId] then
        local rooms = Queues[qId].rooms
        Queues[qId] = nil
        for rid in pairs(rooms) do
          if RoomQueue[rid] == qId then RoomQueue[rid] = nil end
          cancelHistory(rid)
          UpdateRoom(rid)
        end
      end
      return
    end
    local roomId = roomFromParams(tParams)
    if not roomId and qId and Queues[qId] then roomId = next(Queues[qId].rooms) end
    if not roomId and qId and LastPlayRoom and RoomQueue[LastPlayRoom] == nil then roomId = LastPlayRoom end
    if qId and roomId then
      BindQueue(qId, roomId)
      if strCommand == "QUEUE_STATE_CHANGED" then
        Queues[qId].state = tostring(tParams.STATE or "PLAY")
        if Queues[qId].state == "STOP" or Queues[qId].state == "END" then cancelHistory(roomId) end
      elseif strCommand == "QUEUE_INFO_CHANGED" then
        Queues[qId].state = tostring(tParams.QUEUE_STATE or Queues[qId].state or "PLAY")
      elseif strCommand == "QUEUE_STREAM_STATUS_CHANGED" then
        local status = tostring(tParams.STATUS or "")
        if string.find(status, "OK_playing", 1, true) then
          RetryCount[roomId] = 0
          setError("")
        elseif string.find(status, "ERR_", 1, true) then
          StreamFailed(roomId, string.match(status, "ERR_[%w_]+") or "error")
        end
      end
      UpdateMediaInfo(roomId)
      UpdateRoom(roomId)
    end
    return
  elseif strCommand == "SELECT_INTERNET_RADIO_ERROR" or strCommand == "SELECT_AUDIO_URL_ERROR" then
    dbg("stream failed:", tParams.STATION_URL)
    StreamFailed(roomId0 or LastPlayRoom, "select error")
    return
  end

  if strCommand == "SaveCurrent" and not tParams.ARGS then
    CMD.SaveCurrent(nil, nil, {}, roomId0)
    return
  end

  local args = {}
  if tParams.ARGS then
    local ok, parsed = pcall(C4.ParseXml, C4, tParams.ARGS)
    if ok and parsed then
      for _, v in pairs(parsed.ChildNodes or {}) do args[v.Attributes.name] = v.Value end
    end
  end
  local cmd = string.gsub(strCommand or "", "%s+", "")
  dbg("RFP", cmd, "nav=", tParams.NAVID, "room=", roomId0)
  local h = CMD[cmd]
  if h then h(tParams.NAVID, tParams.SEQ, args, roomId0 or tParams.ROOMID) end
end

function OnDriverInit()
  if C4.AllowExecute then C4:AllowExecute(true) end
  print("[RG] build " .. BUILD .. " loaded")
end

function OnDriverLateInit()
  if C4.AllowExecute then C4:AllowExecute(true) end
  C4:urlSetTimeout(15)
  myStations()
  favorites()
  recent()
  searchHistory()
  lastStations()
  logoCache()
  trackArtCache()
  pruneCache(logoCache(), LOGO_MAX)
  pruneCache(trackArtCache(), ART_MAX)
  LastPrune = os.time()
  local ok, v = pcall(function() return C4:GetDriverConfigInfo("version") end)
  C4:UpdateProperty("Driver Version", (ok and v and tostring(v)) or tostring(BUILD))
  C4:UpdateProperty("Places Loaded", Places and tostring(#Places) or "0")
  setError("")
  setTrackError("")
  SetGlobalVars(nil)
  SetCounts()
  for k, v in pairs(Properties or {}) do OnPropertyChanged(k) end
end

function OnDriverDestroyed()
  for k in pairs(Tickets) do Tickets[k] = nil end
  for rid, t in pairs(RetryTimer) do
    if t and t.Cancel then t:Cancel() end
    RetryTimer[rid] = nil
  end
  for rid, t in pairs(HistoryTimers) do
    if t and t.Cancel then t:Cancel() end
    HistoryTimers[rid] = nil
  end
end

function OnPropertyChanged(p)
  dbg("prop", p, "=", Properties[p])
  if p == "API Server" then
    local v = Properties["API Server"]
    if v and v ~= "" then
      API = string.gsub(string.gsub(v, "%s+$", ""), "/+$", "")
      Places = nil
      dbg("API server set to", API)
    end
  elseif p == "History After Seconds" then
    for rid in pairs(RoomStation) do ScheduleHistory(rid) end
  end
end