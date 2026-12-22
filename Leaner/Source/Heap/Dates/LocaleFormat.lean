import Leaner.Source.Heap.Scalar

/-!
Deterministic Date formatting for the UTC host (§21.4.4.38–40). Date
defaults to en-US, Gregorian civil dates and Latin digits. The regional
patterns below define this host's locale data. They do not consult a
system locale, clock, time zone database or external formatter.
-/
namespace Leaner.Source.Heap.Dates.Locale

inductive Required where
  | any | date | time
  deriving DecidableEq, Repr

inductive Region where
  | us | gb | ca | au | de | fr | es | ja | zh
  deriving DecidableEq, Repr

def Region.east (r : Region) : Bool := r == .ja || r == .zh

structure Zone where
  minutes : Int := 0
  utc : Bool := true
  location : String := ""
  summer : Bool := false
  seasonal : Bool := false
  deriving DecidableEq, Repr

structure Preferences where
  region : Region := .us
  cycle : String := ""
  calendar : String := ""
  numbering : String := ""
  deriving Repr, DecidableEq

-- An empty component is absent. The option reader validates each value
-- before passing it on, including fields overridden by later defaults.
structure Format extends Preferences where
  zone : Zone := {}
  weekday : String := ""
  era : String := ""
  year : String := ""
  month : String := ""
  day : String := ""
  dayPeriod : String := ""
  hour : String := ""
  minute : String := ""
  second : String := ""
  fractional : Nat := 0
  zoneName : String := ""
  dateStyle : String := ""
  timeStyle : String := ""
  deriving Repr, DecidableEq

def Format.dateFields (f : Format) : Bool :=
  f.weekday != "" || f.year != "" || f.month != "" || f.day != ""

def Format.timeFields (f : Format) : Bool :=
  f.dayPeriod != "" || f.hour != "" || f.minute != "" || f.second != "" || f.fractional != 0

def Format.explicit (f : Format) : Bool :=
  f.dateFields || f.timeFields || f.era != "" || f.zoneName != ""

def Format.styled (f : Format) : Bool := f.dateStyle != "" || f.timeStyle != ""

/-- ECMA-402 §11.1.2. A date-only request may still include explicit
time fields, and conversely for a time-only request. Era and time zone
name alone do not suppress the usual defaults. -/
def defaults (need : Required) (f : Format) : Format := Id.run do
  if f.styled || (need != .time && f.dateFields) || (need != .date && f.timeFields) then
    return f
  let d := if need == .time then f else
    { f with year := "numeric", month := "numeric", day := "numeric" }
  return if need == .date then d else
    { d with hour := "numeric", minute := "numeric", second := "numeric" }

private def expandStyles (f : Format) : Format := Id.run do
  let r := f.region
  let s := f.dateStyle
  let mut out := f
  if s != "" then
    let short := s == "short"
    let medium := s == "medium"
    let pair := (short || medium) && (r == .de || r == .ja)
    let year := if short && [.us, .au, .de, .es].contains r then "2-digit" else "numeric"
    let month := if pair then "2-digit" else if short then "numeric" else
      if medium then "short" else "long"
    out := { out with year, month, day := if pair then "2-digit" else "numeric"
                      weekday := if s == "full" then "long" else "" }
  let t := f.timeStyle
  if t != "" then
    out := { out with hour := "numeric", minute := "numeric"
                      second := if t == "short" then "" else "numeric"
                      zoneName := if t == "long" then "short" else if t == "full" then "long" else "" }
  return out

private def pad (n : Int) (width := 2) : String :=
  let text := toString n.natAbs
  String.mk (List.replicate (width - text.length) '0') ++ text

private def number (value : Int) (style : String) (pair := false) : String :=
  if style == "" then "" else if pair || style == "2-digit" then pad value else toString value

private def join (left sep right : String) : String :=
  if left == "" then right else if right == "" then left else left ++ sep ++ right

private def initials (s : String) : String :=
  String.mk ((s.toList.take 1).map Char.toUpper)

private def weekday (r : Region) (style : String) (n : Nat) (standalone : Bool) : String := Id.run do
  if style == "" then return ""
  if r == .ja then
    let d := ["日","月","火","水","木","金","土"][n]?.getD ""
    return if style == "long" then d ++ "曜日" else d
  if r == .zh then
    let d := ["日","一","二","三","四","五","六"][n]?.getD ""
    return (if style == "long" then "星期" else if style == "short" then "周" else "") ++ d
  let days := match r with
    | .de => ["Sonntag","Montag","Dienstag","Mittwoch","Donnerstag","Freitag","Samstag"]
    | .fr => ["dimanche","lundi","mardi","mercredi","jeudi","vendredi","samedi"]
    | .es => ["domingo","lunes","martes","miércoles","jueves","viernes","sábado"]
    | _ => ["Sunday","Monday","Tuesday","Wednesday","Thursday","Friday","Saturday"]
  let d := days[n]?.getD ""
  if style == "long" then return d
  if !standalone && r == .au && style == "narrow" then
    return ["Su.","M.","Tu.","W.","Th.","F.","Sa."][n]?.getD ""
  if style == "narrow" then return if r == .es && n == 3 then "X" else initials d
  let s := String.mk (d.toList.take (if r == .de then 2 else 3))
  return if r == .fr then s ++ "." else s

private def monthText (r : Region) (style : String) (n : Nat) (standalone : Bool) : String := Id.run do
  let months := match r with
    | .de => ["Januar","Februar","März","April","Mai","Juni","Juli","August","September",
              "Oktober","November","Dezember"]
    | .fr => ["janvier","février","mars","avril","mai","juin","juillet","août","septembre",
              "octobre","novembre","décembre"]
    | .es => ["enero","febrero","marzo","abril","mayo","junio","julio","agosto","septiembre",
              "octubre","noviembre","diciembre"]
    | _ => ["January","February","March","April","May","June","July","August","September",
             "October","November","December"]
  let m := months[n]?.getD ""
  if style == "long" then return m
  if style == "narrow" then return initials m
  if r == .de then
    let short := if standalone then
      ["Jan","Feb","Mär","Apr","Mai","Jun","Jul","Aug","Sep","Okt","Nov","Dez"]
      else ["Jan.","Feb.","März","Apr.","Mai","Juni","Juli","Aug.","Sept.","Okt.","Nov.","Dez."]
    return short[n]?.getD ""
  if r == .fr then
    let short := ["janv.","févr.","mars","avr.","mai","juin","juil.","août","sept.",
                  "oct.","nov.","déc."]
    return short[n]?.getD ""
  if r == .au && (n == 5 || n == 6) then return m
  if (r == .gb || r == .au || r == .es) && n == 8 then return String.mk (m.toList.take 4)
  return String.mk (m.toList.take 3)

private def eraText (r : Region) (style : String) (before : Bool) : String :=
  if style == "" then "" else
  let long := style == "long"
  let narrow := style == "narrow"
  match r with
  | .de => if before then "v. Chr." else "n. Chr."
  | .fr =>
    if long then (if before then "avant Jésus-Christ" else "après Jésus-Christ")
    else if before then "av. J.-C." else "ap. J.-C."
  | .es =>
    if long then (if before then "antes de Cristo" else "después de Cristo")
    else if before then "a. C." else "d. C."
  | .ja => if narrow then (if before then "BC" else "AD") else if before then "紀元前" else "西暦"
  | .zh => if before then "公元前" else "公元"
  | _ =>
    if long then (if before then "Before Christ" else "Anno Domini")
    else if narrow then (if before then "B" else "A")
    else if before then "BC" else "AD"

private def eastDate (f : Format) (p : Date.Parts) (y w : String) (named : Bool) : String :=
  let zh := f.region == .zh
  let standalone := f.day == "" && f.year == "" && w == ""
  let m := if zh && standalone && f.month == "long" then
      ["一","二","三","四","五","六","七","八","九","十","十一","十二"][p.month.toNat]?.getD ""
    else number (p.month + 1) f.month
  let d := number p.date f.day
  let fields := [y,m,d].filter (· != "")
  let body := if named || fields.length ≤ 1 || (zh && f.weekday == "long") then
      (if y == "" then "" else y ++ "年") ++
      (if m == "" || (zh && standalone && f.month == "narrow") then m else m ++ "月") ++
      (if d == "" then "" else d ++ "日")
    else if zh && f.era != "" then join (join y "-" (pad (p.month + 1))) "-" (pad p.date)
    else String.intercalate "/" fields
  let day := if !zh && w != "" && body != "" && f.weekday != "long" then "(" ++ w ++ ")" else w
  eraText f.region f.era (p.year ≤ 0) ++ body ++ day

private def westDate (f : Format) (p : Date.Parts) (y w : String) (named : Bool) : String :=
  let r := f.region
  let us := r == .us || (r == .ca && (named || f.era != ""))
  let iso := (r == .ca && !named && f.era == "") || (f.calendar == "iso8601" && !named)
  let pair := !named && f.day != "" && f.month != "" &&
    ((f.month == f.day && (iso || r == .gb || r == .fr)) ||
      (r == .au && f.year == "numeric") || (r == .de && f.era != ""))
  let prefixZero := !named && f.day == "" && y != "" &&
    (iso || r == .gb || r == .fr || r == .au)
  let m := if named then monthText r f.month p.month.toNat (y == "" && f.day == "") else
    number (p.month + 1) f.month (pair || prefixZero)
  let d := number p.date f.day pair
  let body := if m == "" && d != "" && y != "" then
      y ++ " (day: " ++ d ++ ")"
    else if iso then join (join y "-" m) "-" d
    else if named && us then join (join m " " d) (if d == "" then " " else ", ") y
    else if named then
      let sep := if r == .es && f.month == "long" then " de " else " "
      let day := if d != "" && r == .de then d ++ "." else d
      join (join day sep m) sep y
    else if us then join (join m "/" d) "/" y
    else if r == .de then
      if d == "" then join m "/" y else
      let short := join d "." m
      if y == "" && d != "" && m != "" then short ++ "." else join short "." y
    else join (join d "/" m) "/" y
  let withEra := join body " " (eraText r f.era (p.year ≤ 0))
  if d == "" || m == "" then join withEra " " w else
    let space := r == .fr || (r == .au && f.month == "long" && f.dateStyle == "")
    let day := if r == .de && f.weekday == "short" then w ++ "." else w
    join day (if space then " " else ", ") withEra

private def dateText (f : Format) (p : Date.Parts) (t : Int) : String :=
  let year := if p.year ≤ 0 then 1 - p.year else p.year
  let y := number (if f.year == "2-digit" then year % 100 else year) f.year
  let w := weekday f.region f.weekday ((t / 86400000 + 4) % 7).toNat (f.day == "")
  let named := ["long","short","narrow"].contains f.month
  if f.region.east && f.calendar != "iso8601" then eastDate f p y w named else westDate f p y w named

private def flexiblePeriod (f : Format) (p : Date.Parts) : String :=
  let h := p.hours
  let noon := h == 12 && (f.minute == "" || p.minutes == 0) &&
    (f.second == "" || p.seconds == 0)
  let narrow := f.dayPeriod == "narrow"
  let long := f.dayPeriod == "long"
  match f.region with
  | .de =>
    if h < 5 then "nachts" else if h < 10 then "morgens"
    else if h < 12 then (if long then "vormittags" else "vorm.")
    else if h < 13 then "mittags"
    else if h < 18 then (if long then "nachmittags" else "nachm.") else "abends"
  | .fr =>
    if h < 12 then (if long then "du matin" else if narrow && h ≥ 4 then "mat." else "matin")
    else if noon then "midi" else if h < 18 then
      (if long then "de l’après-midi" else if narrow then "ap.m." else "après-midi")
    else if long then "du soir" else "soir"
  | .es =>
    if h < 6 then "de la madrugada" else if h < 12 then "de la mañana"
    else if noon then "del mediodía" else if h < 20 then "de la tarde" else "de la noche"
  | .ja =>
    if h < 4 || h ≥ 23 then "夜中" else if h < 12 then "朝" else if noon then "正午"
    else if h < 16 then "昼" else if h < 19 then "夕方" else "夜"
  | .zh =>
    if h < 5 then "凌晨" else if h < 8 then (if long then "清晨" else "早上")
    else if h < 12 then "上午" else if h < 13 then "中午" else if h < 19 then "下午" else "晚上"
  | _ =>
    let brief := narrow && f.region == .ca
    if h < 12 then (if brief then "mor" else "in the morning")
    else if noon then (if f.region == .au then "midday" else if narrow then "n" else "noon")
    else if h < 18 then (if brief then "aft" else "in the afternoon")
    else if h < 21 then (if brief then "eve" else "in the evening")
    else if brief then "night" else "at night"

private def period (f : Format) (p : Date.Parts) (twelve : Bool) : String :=
  if f.dayPeriod != "" && (f.hour == "" || twelve) then flexiblePeriod f p
  else if f.hour == "" || !twelve then "" else
    let am := p.hours < 12
    match f.region with
    | .gb | .au => if am then "am" else "pm"
    | .ca => if am then "a.m." else "p.m."
    | .es => if am then "a. m." else "p. m."
    | .ja => if am then "午前" else "午後"
    | .zh => if am then "上午" else "下午"
    | _ => if am then "AM" else "PM"

def hourCycle (r : Region) (requested : String) : String :=
  if ["h11","h12","h23","h24"].contains requested then requested
  else if [.us,.ca,.au].contains r then "h12" else "h23"

private def hourText (f : Format) (p : Date.Parts) (cycle : String) (twelve : Bool) : String :=
  let h := if cycle == "h11" then p.hours % 12
    else if cycle == "h12" then (p.hours - 1) % 12 + 1
    else if cycle == "h24" && p.hours == 0 then 24
    else p.hours
  let local24 := hourCycle f.region "" == "h23"
  let compact := f.calendar != "iso8601" && (f.region == .ja || f.region == .es ||
    (f.region == .zh && f.minute == "") ||
    (f.timeStyle == "" && local24 &&
      (["short","long"].contains f.zoneName || (cycle == "h24" && f.minute != "" && f.second == ""))))
  number h f.hour (!twelve && !compact)

private def clock (f : Format) (p : Date.Parts) : String := Id.run do
  let r := f.region
  let cycle := hourCycle r f.cycle
  let twelve := cycle == "h11" || cycle == "h12"
  let h := hourText f p cycle twelve
  let suffix := period f p twelve
  let withMinute := f.minute != ""
  let withSecond := f.second != "" || (withMinute && f.fractional != 0)
  let fraction := if f.fractional == 0 then "" else
    String.mk ((pad p.milliseconds 3).toList.take f.fractional)
  let point := if [.de,.fr,.es].contains r then "," else "."
  let second := if withSecond then
      join (if withMinute then pad p.seconds else toString p.seconds) point fraction else fraction
  let minute := if !withMinute then "" else
    if h != "" || withSecond then pad p.minutes else toString p.minutes
  let mut text := ""
  if h != "" && !withMinute then
    let ending := if r == .ja then "時" else if r == .zh then "时" else if twelve then ""
      else if r == .de then " Uhr" else if r == .fr then " h" else ""
    text := h ++ ending
  else if r == .ja && !twelve && f.zoneName == "long" && h != "" && withSecond then
    text := h ++ "時" ++ minute ++ "分" ++ second ++ "秒"
  else
    text := join (join h ":" minute) ":" second
  text := if r.east then suffix ++ text else join text " " suffix
  if h != "" && !withMinute && second != "" then
    let unit := match r with
      | .de => "Sekunde"
      | .fr => "seconde"
      | .es => "segundo"
      | .ja | .zh => "秒"
      | _ => "second"
    text := text ++ " (" ++ unit ++ ": " ++ second ++ ")"
  return text

private def localName (f : Format) : String := Id.run do
  let z := f.zone
  let style := f.zoneName
  if z.location == "" || style == "shortOffset" || style == "longOffset" then return ""
  let long := style == "long" || style == "longGeneric"
  let generic := style == "longGeneric" || style == "shortGeneric"
  let northAmerica := f.region == .us || f.region == .ca
  match z.location with
  | "Japan" | "India" =>
    if generic && !long then return z.location ++ " Time"
    return if long then z.location ++ " Standard Time" else ""
  | "United Kingdom" =>
    if generic then return "United Kingdom Time"
    if !z.seasonal then return ""
    if z.summer then
      return if long then "British Summer Time" else if f.region == .gb then "BST" else ""
    return if long then "Greenwich Mean Time" else "GMT"
  | "France" | "Germany" =>
    if generic && !long then return z.location ++ " Time"
    if !long then
      return if f.region == .gb then (if z.summer then "CEST" else "CET") else ""
    if generic && z.seasonal then return "Central European Time"
    return if z.summer then "Central European Summer Time" else "Central European Standard Time"
  | _ =>
    if !long && !northAmerica then return ""
    let name := if long then z.location else initials z.location
    if generic && z.seasonal then return name ++ (if long then " Time" else "T")
    if long then return name ++ (if z.summer then " Daylight Time" else " Standard Time")
    return name ++ (if z.summer then "DT" else "ST")

private def zoneText (f : Format) : String := Id.run do
  let style := f.zoneName
  if style == "" then return ""
  let localLabel := localName f
  if localLabel != "" then return localLabel
  if f.zone.utc && style == "short" then return "UTC"
  if f.zone.utc && style == "long" then
    return match f.region with
      | .de => "Koordinierte Weltzeit"
      | .fr => "temps universel coordonné"
      | .es => "tiempo universal coordinado"
      | .ja => "協定世界時"
      | .zh => "协调世界时"
      | _ => "Coordinated Universal Time"
  let long := ["long","longOffset","longGeneric"].contains style
  let offset := f.zone.minutes
  if !f.zone.utc && offset == 0 && !["longOffset","shortOffset"].contains style then
    return if long then "Greenwich Mean Time" else "GMT"
  let mark := if f.region == .fr then "UTC" else "GMT"
  let sign := if offset < 0 then (if f.region == .fr then "−" else "-") else "+"
  let hours := pad (offset.natAbs / 60) (if long then 2 else 1)
  let minutes := if offset % 60 == 0 && !long then "" else ":" ++ pad (offset.natAbs % 60)
  return mark ++ sign ++ hours ++ minutes

private def dateTime (f : Format) (p : Date.Parts) (ms : Int) : String :=
  let d := dateText f p ms
  let clockTime := clock f p
  let z := zoneText f
  let r := f.region
  let twelve := ["h11","h12"].contains (hourCycle r f.cycle)
  let time := if r == .zh then
      join z (if twelve || !["short","long"].contains f.zoneName then "" else " ") clockTime
    else if r == .es && !twelve && ["long","longGeneric"].contains f.zoneName then
      join clockTime " " ("(" ++ z ++ ")")
    else join clockTime " " z
  let sep := if r.east then " " else if clockTime == "" then ", "
    else if f.month == "long" then
      match r with
      | .de => " um "
      | .fr => " à "
      | .es => if f.weekday == "" then " a las " else ", "
      | _ => " at "
    else if r == .fr && f.month != "short" then " " else ", "
  join d sep time

private def localizeDigits (numbering : String) (s : String) : Units :=
  let start : Nat := match numbering with
    | "arab" => 0x0660
    | "arabext" => 0x06f0
    | "deva" => 0x0966
    | "beng" => 0x09e6
    | "thai" => 0x0e50
    | "fullwide" => 0xff10
    | _ => 48
  let text := utf16 s
  if start == 48 then text else
    text.map fun u => if 48 ≤ u && u ≤ 57 then (start + u.toNat - 48).toUInt16 else u

/-- Apply the selected display offset after clipping. The shifted civil
time may cross a TimeClip boundary without making the Date invalid. -/
def render (need : Required) (f : Format) (ms : Int) : Units :=
  let adjusted := ms + f.zone.minutes * 60000
  let out := expandStyles (defaults need f)
  localizeDigits f.numbering (dateTime out (Date.parts adjusted) adjusted)

theorem explicit_date (f : Format) (h : f.dateFields = true) :
    defaults .date f = f := by simp [defaults, h, Id.run]

theorem explicit_time (f : Format) (h : f.timeFields = true) :
    defaults .time f = f := by simp [defaults, h, Id.run]

example : render .date {} 0 = utf16 "1/1/1970" := rfl
example : render .time {} 0 = utf16 "12:00:00 AM" := rfl
example : render .any {} (-1) = utf16 "12/31/1969, 11:59:59 PM" := rfl
example : render .any { region := .gb } 0 = utf16 "01/01/1970, 00:00:00" := rfl

/-- Selecting component defaults twice does not introduce another field. -/
theorem defaults_stable (need : Required) (f : Format) :
    defaults need (defaults need f) = defaults need f := by
  cases need <;> cases hs : f.styled <;> cases hd : f.dateFields <;> cases ht : f.timeFields <;>
    simp [defaults, Id.run, hs, hd, ht] <;> rfl

/-- The local civil fields determine the captured UTC time once the
selected offset is known, even outside the Date clipping interval. -/
theorem localized_reconstruction (zone : Zone) (ms : Int) :
    let p := Date.parts (ms + zone.minutes * 60000)
    86400000 * (Date.firstDay p.year p.month + p.date - 1) +
      (((p.hours * 60 + p.minutes) * 60 + p.seconds) * 1000 + p.milliseconds) -
        zone.minutes * 60000 = ms := by
  have h := Date.reconstruct (ms + zone.minutes * 60000)
  dsimp only at h ⊢
  rw [h, Int.add_sub_cancel]

example : render .any { region := .de, dateStyle := "long", timeStyle := "short" } 0 =
    utf16 "1. Januar 1970 um 00:00" := rfl

example : render .any { zone := { minutes := -300, utc := false }, cycle := "h23" } 0 =
    utf16 "12/31/1969, 19:00:00" := rfl

end Leaner.Source.Heap.Dates.Locale
