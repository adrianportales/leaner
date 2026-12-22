import Leaner.Source.Heap.Dates.LocaleFormat

/-!
Date locale methods in the single-realm host. The Date slot is captured
before any conversion. The requests for locales and format options follow
ECMA-402 §§9.2, 11.1.2, 20.4. Only the selected Gregorian date profiles
defined in LocaleFormat are available, with en-US as the fallback locale.
-/
namespace Leaner.Source.Heap.Dates.Locale

private def text (s : Units) : String :=
  String.mk (s.map fun u => Char.ofNat u.toNat)

-- Split on ASCII hyphens and retain empty subtags for validation.
private def subtags (s : String) : List String := Id.run do
  let mut words := []
  let mut rev := []
  for c in s.toList do
    if c == '-' then
      words := String.mk rev.reverse :: words
      rev := []
    else rev := c.toLower :: rev
  return (String.mk rev.reverse :: words).reverse

private def validPart (s : String) : Bool :=
  s.length > 0 && s.length ≤ 8 && s.toList.all Char.isAlphanum

private def isRegion (s : String) : Bool :=
  (s.length == 2 && s.toList.all Char.isAlpha) || (s.length == 3 && s.toList.all Char.isDigit)

private def language (tags : List String) : Option (String × String) := do
  let lang :: rest := tags | none
  guard (lang.toList.all Char.isAlpha && lang.length ≥ 2 && lang.length != 4)
  let rest := match rest with
    | script :: tail => if script.length == 4 && script.toList.all Char.isAlpha then tail else rest
    | [] => []
  let (region, variants) := match rest with
    | r :: tail => if isRegion r then (r, tail) else ("", rest)
    | [] => ("", [])
  let mut seen := []
  for v in variants do
    guard (v.length ≥ 5 || (v.length == 4 && (v.toList.headD ' ').isDigit))
    guard (!seen.contains v)
    seen := v :: seen
  return (lang, region)

private def profile (lang region : String) : Option Region :=
  match lang with
  | "en" =>
    if ["gb","uk","826"].contains region then some .gb
    else if region == "ca" || region == "124" then some .ca
    else if region == "au" || region == "036" then some .au
    else some .us
  | "de" => some .de
  | "fr" => some .fr
  | "es" => some .es
  | "ja" => some .ja
  | "zh" => some .zh
  | _ => none

private def transformKey (s : String) : Bool :=
  match s.toList with
  | [a,b] => a.isAlpha && b.isDigit
  | _ => false

private def transform (tags : List String) : Option Unit := do
  let (lang, fields) := tags.span (fun s => !transformKey s)
  if !lang.isEmpty then discard <| language lang
  let mut needsType := false
  for field in fields do
    if transformKey field then
      guard (!needsType)
      needsType := true
    else
      guard (field.length ≥ 3)
      needsType := false
  guard (!needsType)

-- Collect only the Unicode extension keys relevant to this formatter.
-- Repeated keys keep their first value. Validate all subsequent subtags.
private def unicodeKeys (tags : List String) : Option (List (String × String)) := do
  let mut key := ""
  let mut parts := []
  let mut values := []
  for part in tags ++ [""] do
    if part.length == 2 || part == "" then
      if part != "" then guard ((part.toList[1]?.getD ' ').isAlpha)
      if key != "" && (values.lookup key).isNone then
        values := (key, String.intercalate "-" parts.reverse) :: values
      key := part
      parts := []
    else parts := part :: parts
  return values

/-- A missing outer result is malformed. A missing inner result is a
well-formed tag with no matching regional data. Validate the entire tag,
including unrelated extensions, even if no data will be selected. -/
private def requestLocale (s : Units) : Option (Option Preferences) := do
  let tags := subtags (text s)
  guard (tags.all validPart)
  let (base, extensions) := tags.span (fun part => part.length > 1)
  let (lang, region) ← language base
  let mut seen := []
  let mut key := ""
  let mut rev := []
  let mut keys := []
  for part in extensions ++ [""] do
    if part == "" || (part.length == 1 && key != "x") then
      if key != "" then
        guard (!rev.isEmpty)
        if key == "u" then keys ← unicodeKeys rev.reverse
        if key == "t" then transform rev.reverse
      guard (!seen.contains part)
      seen := part :: seen
      key := part
      rev := []
    else rev := part :: rev
  let some r := profile lang region | return none
  return some { region := r, cycle := (keys.lookup "hc").getD ""
                calendar := (keys.lookup "ca").getD "", numbering := (keys.lookup "nu").getD "" }

private def locales (v : Val) : Eval Preferences := do
  if v == .undefined then return {}
  if let .prim (.string tag) := v then
    let some selected := requestLocale tag | fault .rangeError
    return selected.getD {}
  let id ← toObject v
  let mut selected := none
  for i in steps (← lengthOf id) do
    if !(← hasKey id (.index i)) then continue
    let item ← getKey id (.index i)
    let units ← match item with
      | .prim (.string s) => pure s
      | .obj _ => toUnits item
      | _ => fault .typeError
    let some candidate := requestLocale units | fault .rangeError
    if selected.isNone then selected := candidate
  return selected.getD {}

private def twoDigits (a b : Char) : Option Int := do
  guard (a.isDigit && b.isDigit)
  return (Int.ofNat (a.toNat - 48)) * 10 + Int.ofNat (b.toNat - 48)

private def numericZone (s : String) : Option Zone := do
  let sign :: a :: b :: rest := s.toList | none
  guard (sign == '+' || sign == '-' || sign == '−')
  let h ← twoDigits a b
  let m ← match rest with
    | [] => some 0
    | [x,y] | [':',x,y] => twoDigits x y
    | _ => none
  guard (h < 24 && m < 60)
  let value := h * 60 + m
  return { minutes := if sign == '+' then value else -value, utc := false }

-- Selected IANA tzdb 2025c rules (northamerica, europe and asia).
-- The transition instants below use UTC. Months are one-based here.
private def sunday (year month day : Int) : Int :=
  let first := Date.firstDay year (month - 1) + day - 1
  first + (3 - first) % 7

private def lastSunday (year month : Int) : Int :=
  let last := Date.firstDay year month - 1
  last - (last + 4) % 7

private def instant (day hour : Int) : Int := (day * 24 + hour) * 3600000

private def american (t y hours : Int) (location : String) : Zone :=
  let start := if y == 1974 then Date.firstDay y 0 + 5
    else if y == 1975 then lastSunday y 2
    else if y < 1987 then lastSunday y 4
    else if y < 2007 then sunday y 4 1
    else sunday y 3 8
  let finish := if y < 2007 then lastSunday y 10 else sunday y 11 1
  -- 02:00 local standard time in spring and 02:00 daylight time in fall.
  let summer := instant start (2 - hours) ≤ t && t < instant finish (1 - hours)
  { minutes := hours * 60 + (if summer then 60 else 0)
    utc := false, location, summer, seasonal := true }

private def european (t y : Int) (location : String) : Zone :=
  let uk := location == "United Kingdom"
  let seasonal := if uk then t ≥ instant (Date.firstDay 1971 9 + 30) 2
    else if location == "France" then y ≥ 1976 else y ≥ 1980
  let start := if uk && y ≤ 1980 then instant (sunday y 3 16) 2
    else if y == 1976 then instant (lastSunday y 3) 0
    else if y < 1981 then instant (sunday y 4 1) 1
    else instant (lastSunday y 3) 1
  let finish := if uk && y ≤ 1980 then instant (sunday y 10 23) 2
    else if uk && y < 1996 then instant (sunday y 10 (if y < 1990 then 23 else 22)) 1
    else if y == 1976 then instant (lastSunday y 9) (-1)
    else if y == 1978 then instant (Date.firstDay y 9) 1
    else instant (lastSunday y (if y < 1996 then 9 else 10)) 1
  let summer := seasonal && start ≤ t && t < finish
  { minutes := (if uk && seasonal then 0 else 60) + (if summer then 60 else 0)
    utc := false, location, summer, seasonal }

private def namedZone (s : String) (ms : Int) : Option Zone :=
  let year := (Date.parts ms).year
  match s with
  | "america/new_york" | "us/eastern" => some (american ms year (-5) "Eastern")
  | "america/chicago" | "us/central" => some (american ms year (-6) "Central")
  | "america/denver" | "us/mountain" => some (american ms year (-7) "Mountain")
  | "america/los_angeles" | "us/pacific" => some (american ms year (-8) "Pacific")
  | "america/phoenix" | "us/arizona" => some { minutes := -420, utc := false, location := "Mountain" }
  | "pacific/honolulu" | "us/hawaii" =>
    some { minutes := -600, utc := false, location := "Hawaii-Aleutian" }
  | "europe/london" | "gb" | "gb-eire" => some (european ms year "United Kingdom")
  | "europe/berlin" => some (european ms year "Germany")
  | "europe/paris" => some (european ms year "France")
  | "asia/tokyo" | "japan" => some { minutes := 540, utc := false, location := "Japan" }
  | "asia/kolkata" | "asia/calcutta" => some { minutes := 330, utc := false, location := "India" }
  | _ => none

private def timeZone (v : Val) (ms : Int) : Eval Zone := do
  if v == .undefined then return {}
  let s := String.mk ((text (← toUnits v)).toList.map Char.toLower)
  if let some zone := numericZone s then return zone
  if ["utc","uct","gmt","gmt0","gmt+0","gmt-0","greenwich","zulu","universal",
      "etc/utc","etc/uct","etc/gmt","etc/gmt0","etc/gmt+0","etc/gmt-0","etc/greenwich",
      "etc/zulu","etc/universal"].contains s then return {}
  if let some zone := namedZone s ms then return zone
  -- The IANA Etc/GMT identifiers follow the reversed POSIX sign.
  if "etc/gmt".toList.isPrefixOf s.toList then
    let sign :: digits := s.toList.drop 7 | fault .rangeError
    if digits.length > 2 then fault .rangeError
    let some n := (String.mk digits).toNat? | fault .rangeError
    if toString n != String.mk digits then fault .rangeError
    if sign == '+' && n ≤ 12 then return { minutes := -(Int.ofNat n) * 60, utc := false }
    if sign == '-' && n ≤ 14 then return { minutes := Int.ofNat n * 60, utc := false }
  fault .rangeError

private def field (id : Nat) (name : String) (choices : List String) : Eval String := do
  let value ← getName id name
  if value == .undefined then return ""
  let s := text (← toUnits value)
  if !choices.contains s then fault .rangeError
  return s

private def unicodeType (id : Nat) (name fallback : String) : Eval String := do
  let value ← getName id name
  if value == .undefined then return fallback
  let parts := subtags (text (← toUnits value))
  if !parts.all (fun s => validPart s && s.length ≥ 3) then fault .rangeError
  return String.intercalate "-" parts

private def fraction (id : Nat) : Eval Nat := do
  let value ← getName id "fractionalSecondDigits"
  if value == .undefined then return 0
  let n ← toNumber value
  if !n.isFinite || n.lt (.ofNat 1) || (JS.Number.ofNat 3).lt n then fault .rangeError
  return n.truncInt.toNat

private def labels := ["long","short","narrow"]
private def numbers := ["numeric","2-digit"]
private def styles := ["full","long","medium","short"]

-- CoerceOptionsToObject treats omitted options as a null-prototype
-- record and boxes other primitives except null. Access each property
-- once, in order, with immediate conversion and validation.
private def options (need : Required) (pref : Preferences) (v : Val) (ms : Int) : Eval Format := do
  if v == .undefined then return { toPreferences := pref }
  let id ← toObject v
  discard <| field id "localeMatcher" ["lookup","best fit"]
  let calendar ← unicodeType id "calendar" pref.calendar
  let numbering ← unicodeType id "numberingSystem" pref.numbering
  let hour12 ← getName id "hour12"
  let hc ← field id "hourCycle" ["h11","h12","h23","h24"]
  let cycle := if hour12 == .undefined then (if hc == "" then pref.cycle else hc)
    else if !hour12.truthy then "h23" else if pref.region == .ja then "h11" else "h12"
  let zone ← timeZone (← getName id "timeZone") ms
  let weekday ← field id "weekday" labels
  let era ← field id "era" labels
  let year ← field id "year" numbers
  let month ← field id "month" (numbers ++ labels)
  let day ← field id "day" numbers
  let dayPeriod ← field id "dayPeriod" labels
  let hour ← field id "hour" numbers
  let minute ← field id "minute" numbers
  let second ← field id "second" numbers
  let fractional ← fraction id
  let zoneName ← field id "timeZoneName"
    ["short","long","shortOffset","longOffset","shortGeneric","longGeneric"]
  discard <| field id "formatMatcher" ["basic","best fit"]
  let dateStyle ← field id "dateStyle" styles
  let timeStyle ← field id "timeStyle" styles
  let f : Format := { region := pref.region, cycle, calendar, numbering, zone
                      weekday, era, year, month, day, dayPeriod, hour, minute, second
                      fractional, zoneName, dateStyle, timeStyle }
  if f.styled && (f.explicit || (need == .date && timeStyle != "") ||
      (need == .time && dateStyle != "")) then fault .typeError
  return f

def format (need : Required) (value : JS.Number) (args : List Val) : Eval Val := do
  if value.isNaN then return .str "Invalid Date"
  let pref ← locales (arg args)
  let ms := value.truncInt
  let f ← options need pref (arg args 1) ms
  -- UTC and explicit offsets cover the full TimeClip range. Regional
  -- rules begin in 1969. Preserve option errors before reporting the
  -- model limit for older regional transitions.
  if f.zone.location != "" && ms < -31536000000 then
    block "regional Date formatting before 1969"
  return .string (render need f ms)

theorem invalid_date (need : Required) (args : List Val) (c : Context) :
    format need .nan args c = .ok (.str "Invalid Date") c := rfl

-- Each regional clock transition below starts on the stated Sunday.
private theorem sunday_spec (year month day : Int) :
    let base := Date.firstDay year (month - 1) + day - 1
    let d := sunday year month day
    base ≤ d ∧ d < base + 7 ∧ (d + 4) % 7 = 0 := by
  simp only [sunday]
  omega

private theorem lastSunday_spec (year month : Int) :
    let stop := Date.firstDay year month
    let d := lastSunday year month
    stop - 7 ≤ d ∧ d < stop ∧ (d + 4) % 7 = 0 := by
  simp only [lastSunday]
  omega

example : (namedZone "america/new_york" 1710053999999).map (·.minutes) = some (-300) := rfl
example : (namedZone "america/new_york" 1710054000000).map (·.minutes) = some (-240) := rfl
example : requestLocale (utf16 "en-US-1996-1996") = none := rfl
example : requestLocale (utf16 "en-u-hc-h24-u-nu-latn") = none := rfl

end Leaner.Source.Heap.Dates.Locale
