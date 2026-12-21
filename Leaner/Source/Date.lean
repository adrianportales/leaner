import Leaner.Source.Operators

/-!
ECMA-262 2025 §21.4 with UTC as the host time zone. The caller owns
the private [[DateValue]] slot, evaluates all arguments left to right,
and stores the returned Number after a successful setter. A Number
slot holds clipped milliseconds or NaN. There is no clock or locale
dependency.
-/
namespace Leaner.Source.Date

open JS.Number

private abbrev Units := List UInt16
private def ascii (s : String) : Units := s.toList.map (fun c => c.toNat.toUInt16)

private def limit : Nat := 8640000000000000

/-- Check the original magnitude before truncating. Conversion back from
an integer canonicalizes both zero signs to the epoch's positive zero. -/
def timeClip : JS.Number → JS.Number
  | .finite s m =>
    let n := units m.val
    if n > limit * scale then .nan else ofInt (signed s (n / scale))
  | _ => .nan

private def clipInt (t : Int) : JS.Number :=
  if t.natAbs > limit then .nan else ofInt t

/-- UTC fields with zero-based months and one-based dates. -/
structure Parts where
  year : Int
  month : Int
  date : Int
  hours : Int
  minutes : Int
  seconds : Int
  milliseconds : Int

/-- The epoch day of the first of a month in 0..11.
Count from March of year zero, placing leap days last in the year.
March to July and August to December each cover 153 days. January and
February use the preceding March as their origin. -/
def firstDay (year month : Int) : Int :=
  let y := if month < 2 then year - 1 else year
  let m := (month + 10) % 12
  365 * y + y / 4 - y / 100 + y / 400 + (153 * m + 2) / 5 - 719468

/-- Split days into 400-year cycles, centuries, four-year blocks, and
years. The last century of a cycle and last year of a four-year block
can contain an extra day. Euclidean division also covers negative dates. -/
def parts (t : Int) : Parts :=
  let d := t / 86400000 + 719468
  let era := d / 146097
  let c := min (d % 146097 / 36524) 3
  let days := d % 146097 - 36524 * c
  let q := days / 1461
  let y := min (days % 1461 / 365) 3
  let year := 400 * era + 100 * c + 4 * q + y
  let day := days % 1461 - 365 * y
  let m := (5 * day + 2) / 153
  ⟨if m ≥ 10 then year + 1 else year, (m + 2) % 12, day - (153 * m + 2) / 5 + 1,
    t / 3600000 % 24, t / 60000 % 60, t / 1000 % 60, t % 1000⟩

private def weekday (t : Int) : Int := (t / 86400000 + 4) % 7

private def number (v : Value) : Except Fault JS.Number := do
  let .number n ← unary .plus v | throw .typeError
  return n

/-- Convert each present argument, including arguments after a NaN.
An omitted argument uses the default. An explicit undefined becomes NaN.
Extra arguments have already been evaluated and are not coerced. -/
private def coerce : List Value → List JS.Number → Except Fault (List JS.Number)
  | _, [] => .ok []
  | [], ds => .ok ds
  | x :: xs, _ :: ds => do
    let n ← number x
    return n :: (← coerce xs ds)

/-- MakeDay normalizes negative and oversized months before adding the
day offset. Keep the first of the month outside TimeClip when necessary,
including the partial month containing the lower endpoint. -/
private def makeDay (legacy : Bool) (year month date : Int) : JS.Number :=
  let y := if legacy && 0 ≤ year && year ≤ 99 then year + 1900 else year
  let ym := (ofInt y).add (ofInt (month / 12))
  if !ym.isFinite then .nan else
    let start := firstDay ym.truncInt (month % 12)
    ((ofInt start).add (ofInt date)).sub (ofNat 1)

-- MakeTime and MakeDate require ordered binary64 arithmetic, especially
-- when large fields of opposite signs cancel.
private def makeTime (h m s ms : Int) : JS.Number :=
  let hours := (ofInt h).mul (ofNat 3600000)
  let minutes := (ofInt m).mul (ofNat 60000)
  let seconds := (ofInt s).mul (ofNat 1000)
  ((hours.add minutes).add seconds).add (ofInt ms)

private def build (legacy : Bool) (fields : List JS.Number) : JS.Number :=
  if !fields.all JS.Number.isFinite then .nan else
    match fields.map JS.Number.truncInt with
    | [year, month, date, h, m, s, ms] =>
      let day := makeDay legacy year month date
      let time := makeTime h m s ms
      timeClip ((day.mul (ofNat 86400000)).add time)
    | _ => .nan

def utc (args : List Value) : Except Fault Value := do
  let fields ← coerce args [.nan, zero, ofNat 1, zero, zero, zero, zero]
  return .number (build true fields)

inductive Get where
  | time | fullYear | month | date | day | hours | minutes | seconds | milliseconds
  | timezoneOffset | isoString | utcString | json | dateString | timeString | string
  deriving Repr, DecidableEq

inductive Set where
  | time | fullYear | month | date | hours | minutes | seconds | milliseconds
  deriving Repr, DecidableEq

private def spanFields : Set → Nat × Nat
  | .fullYear => (0, 3)
  | .month => (1, 2)
  | .date => (2, 1)
  | .hours => (3, 4)
  | .minutes => (4, 3)
  | .seconds => (5, 2)
  | .milliseconds => (6, 1)
  | .time => (0, 1)

/-- On an invalid date only setTime and setFullYear can restore a value.
The latter defaults its other fields from the epoch, without remapping
years in 0..99. All setters still coerce their supplied fields. -/
def set (op : Set) (slot : Value) (args : List Value) : Except Fault Value := do
  let .number n := slot | throw .typeError
  if op = .time then return .number (timeClip (← number (args.headD .undefined)))
  let t := timeClip n
  let p := parts t.truncInt
  let fields := [p.year, p.month, p.date, p.hours, p.minutes, p.seconds, p.milliseconds].map ofInt
  let (i, count) := spanFields op
  let defaults := .nan :: ((fields.drop (i + 1)).take (count - 1))
  let changed ← coerce args defaults
  if t.isNaN && op != .fullYear then return .number .nan
  return .number (build false (fields.take i ++ changed ++ fields.drop (i + count)))

private def weekdays := ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"]
private def months := ["Jan", "Feb", "Mar", "Apr", "May", "Jun",
                       "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]

private def pad (n : Int) (width : Nat := 2) : String :=
  let s := toString n.natAbs
  String.mk (List.replicate (width - s.length) '0') ++ s

private def yearText (year : Int) (iso : Bool) : String :=
  if iso && (year < 0 || year > 9999) then
    (if year < 0 then "-" else "+") ++ pad year 6
  else (if year < 0 then "-" else "") ++ pad year 4

private def clockText (p : Parts) : String :=
  pad p.hours ++ ":" ++ pad p.minutes ++ ":" ++ pad p.seconds

private def isoText (p : Parts) : String :=
  yearText p.year true ++ "-" ++ pad (p.month + 1) ++ "-" ++ pad p.date ++ "T" ++
    clockText p ++ "." ++ pad p.milliseconds 3 ++ "Z"

private def display (op : Get) (t : Int) (p : Parts) : String :=
  let day := weekdays[(weekday t).toNat]?.getD ""
  let month := months[p.month.toNat]?.getD ""
  let year := yearText p.year false
  if op = .utcString then
    day ++ ", " ++ pad p.date ++ " " ++ month ++ " " ++ year ++ " " ++ clockText p ++ " GMT"
  else
    let date := day ++ " " ++ month ++ " " ++ pad p.date ++ " " ++ year
    let time := clockText p ++ " GMT+0000 (Coordinated Universal Time)"
    if op = .dateString then date else if op = .timeString then time else date ++ " " ++ time

private def invalid : Get → Except Fault Value
  | .isoString => .error .rangeError
  | .json => .ok .null
  | .dateString | .timeString | .utcString | .string => .ok (.string (ascii "Invalid Date"))
  | _ => .ok (.number .nan)

/-- getTime and valueOf share .time. The host's local and UTC getters
coincide and the timezone offset is zero for every valid date. -/
def get (op : Get) (slot : Value) : Except Fault Value := do
  let .number n := slot | throw .typeError
  let clipped := timeClip n
  if clipped.isNaN then invalid op else
    let t := clipped.truncInt
    let p := parts t
    return match op with
    | .time => .number clipped
    | .fullYear => .number (ofInt p.year)
    | .month => .number (ofInt p.month)
    | .date => .number (ofInt p.date)
    | .day => .number (ofInt (weekday t))
    | .hours => .number (ofInt p.hours)
    | .minutes => .number (ofInt p.minutes)
    | .seconds => .number (ofInt p.seconds)
    | .milliseconds => .number (ofInt p.milliseconds)
    | .timezoneOffset => .number zero
    | .isoString | .json => .string (ascii (isoText p))
    | .dateString | .timeString | .utcString | .string => .string (ascii (display op t p))

private def decimal (c : UInt16) : Bool := 48 ≤ c && c ≤ 57

private def digits (count : Nat) (s : Units) : Option (Int × Units) := do
  let (head, tail) := s.splitAt count
  guard (head.length == count && head.all decimal)
  let n := head.foldl (fun a c => a * 10 + (c.toNat - 48)) 0
  return (Int.ofNat n, tail)

private def readYear : Units → Option (Int × Units)
  | 43 :: xs => digits 6 xs
  | 45 :: xs => do
    let (y, tail) ← digits 6 xs
    guard (y != 0)
    return (-y, tail)
  | s => digits 4 s

private def optionalField : Units → Option (Int × Units)
  | 45 :: xs => digits 2 xs
  | s => some (1, s)

private def seconds (hour : Int) : Units → Option (Int × Int × Units)
  | 58 :: xs => do
    let (sec, rest) ← digits 2 xs
    guard (sec < 60)
    if let 46 :: tail := rest then
      let (fraction, suffix) := tail.span decimal
      guard (!fraction.isEmpty && (hour != 24 || fraction.all (· == 48)))
      let (ms, _) ← digits 3 (fraction.take 3 ++ [48, 48, 48])
      return (sec, ms, suffix)
    return (sec, 0, rest)
  | s => some (0, 0, s)

private def readClock (s : Units) : Option (Int × Units) := do
  let (h, 58 :: tail) ← digits 2 s | none
  let (m, rest) ← digits 2 tail
  let (sec, ms, suffix) ← seconds h rest
  guard (m < 60 && (h < 24 || (h == 24 && m == 0 && sec == 0 && ms == 0)))
  return (((h * 60 + m) * 60 + sec) * 1000 + ms, suffix)

private def offset : Units → Option Int
  | [] | [90] | [122] => some 0
  | sign :: tail => do
    guard (sign == 43 || sign == 45)
    let (h, rest) ← digits 2 tail
    let body := match rest with | 58 :: xs => xs | _ => rest
    let (m, []) ← digits 2 body | none
    guard (h < 24 && m < 60)
    let ms := (h * 60 + m) * 60000
    return if sign == 45 then -ms else ms

private def parseISO (s : Units) : Option Int := do
  let (y, tail) ← readYear s
  let (m, tail) ← optionalField tail
  let (d, tail) ← optionalField tail
  guard (1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ 31)
  let date := (firstDay y (m - 1) + d - 1) * 86400000
  match tail with
  | [] | [90] | [122] => return date
  | 84 :: clock | 116 :: clock | 32 :: clock => do
    let (time, suffix) ← readClock clock
    return date + time - (← offset suffix)
  | _ => none

/-- Accept precisely our own toUTCString and toString output, including
expanded and early years. Re-rendering checks weekday, separators and zone
without admitting locale-dependent or ambiguous numeric heuristics. -/
private def parseDisplay (s : Units) : Option Int := do
  let gmt := s[3]? == some 44
  let monthName := (s.drop (if gmt then 8 else 4)).take 3
  let m := months.findIdx (fun name => ascii name == monthName)
  guard (m < 12)
  let (day, _) ← digits 2 (s.drop (if gmt then 5 else 8))
  let yearPart := s.drop (if gmt then 12 else 11)
  let (negative, body) := match yearPart with | 45 :: xs => (true, xs) | _ => (false, yearPart)
  let size := (body.take 7).takeWhile decimal |>.length
  guard (4 ≤ size && size ≤ 6)
  let (year, 32 :: clock) ← digits size body | none
  let (time, _) ← readClock clock
  let t := (firstDay (if negative then -year else year) m + day - 1) * 86400000 + time
  let op := if gmt then Get.utcString else Get.string
  guard (ascii (display op t (parts t)) == s)
  return t

/-- ECMA-262 §21.4.1.32 including signed six-digit years and 24:00.
The fixed UTC host also accepts lowercase t/z, a space in place of T,
Z on a date alone, compact offsets and nonempty fractions of any length
(truncated to milliseconds). Other implementation-dependent syntax such
as slash dates, bare short numbers and locale strings returns NaN. -/
def parse (arg : Value) : Except Fault Value :=
  let s := arg.text
  let t := parseISO s <|> parseDisplay s
  .ok (.number (t.map clipInt |>.getD .nan))

/-- The deterministic profile admits only explicit constructor inputs.
A missing argument list would require an ambient clock. The lowerer
rejects that call, with a defensive failure here for a malformed tree. -/
def construct (args : List Value) : Except Fault Value :=
  match args with
  | [] => .error .typeError
  | [.string s] => parse (.string s)
  | [v] => do return .number (timeClip (← number v))
  | _ => utc args

theorem firstDay_cycle (year month : Int) :
    firstDay (year + 400) month = firstDay year month + 146097 := by
  simp only [firstDay]
  split <;> omega

private theorem month_origin (y m : Int) (h : 0 ≤ m ∧ m < 12) :
    firstDay (if m ≥ 10 then y + 1 else y) ((m + 2) % 12) =
      365 * y + y / 4 - y / 100 + y / 400 + (153 * m + 2) / 5 - 719468 := by
  have month : ((m + 2) % 12 + 10) % 12 = m := by omega
  have year : (if (m + 2) % 12 < 2 then (if m ≥ 10 then y + 1 else y) - 1
               else if m ≥ 10 then y + 1 else y) = y := by
    split <;> split <;> omega
  simp only [firstDay, month, year]

private theorem year_origin (e c q y : Int) (hc : 0 ≤ c ∧ c < 4)
    (hq : 0 ≤ q ∧ q < 25) (hy : 0 ≤ y ∧ y < 4) :
    let start := 400 * e + 100 * c + 4 * q + y
    365 * start + start / 4 - start / 100 + start / 400 =
      146097 * e + 36524 * c + 1461 * q + 365 * y := by
  intro start
  have four : start / 4 = 100 * e + 25 * c + q := by omega
  have century : start / 100 = 4 * e + c := by omega
  have era : start / 400 = e := by omega
  omega

theorem calendar_reconstruction (t : Int) :
    let p := parts t
    firstDay p.year p.month + p.date - 1 = t / 86400000 := by
  simp only [parts]
  rw [month_origin, year_origin] <;> omega

theorem clock_reconstruction (t : Int) :
    let p := parts t
    ((p.hours * 60 + p.minutes) * 60 + p.seconds) * 1000 + p.milliseconds = t % 86400000 := by
  simp only [parts]
  omega

/-- Splitting an integer millisecond count into Gregorian fields loses
no information, including for times before the epoch. -/
theorem reconstruct (t : Int) :
    let p := parts t
    86400000 * (firstDay p.year p.month + p.date - 1) +
      (((p.hours * 60 + p.minutes) * 60 + p.seconds) * 1000 + p.milliseconds) = t := by
  dsimp only
  have calendar := calendar_reconstruction t
  have clock := clock_reconstruction t
  dsimp only at calendar clock
  rw [calendar, clock, Int.ediv_add_emod]

theorem invalid_iso : get .isoString (.number .nan) = .error .rangeError := rfl
theorem invalid_json : get .json (.number .nan) = .ok .null := rfl

theorem clip_zero (s : Bool) : timeClip (.finite s 0) = zero := by
  cases s <;> decide +kernel

theorem clip_outside (s : Bool) (m : Fin 0x7ff0000000000000)
    (h : 8640000000000000 * scale < units m.val) :
    timeClip (.finite s m) = .nan := by
  simp only [timeClip, limit]
  exact if_pos h

example : construct [] = .error .typeError := rfl

example : (utc [.number (ofNat 70)]).toOption = some (.number zero) := by decide +kernel

example : (utc [.number (ofNat 70), .undefined]).toOption =
    some (.number .nan) := by decide +kernel

example : (parse (.string (ascii "1969-12-31T19:00:00-05:00"))).toOption =
    some (.number zero) := by decide +kernel

example : (parse (.string (ascii "1969-12-31T24:00Z"))).toOption =
    some (.number zero) := by decide +kernel

example : (parse (.string (ascii "-000000-01-01"))).toOption =
    some (.number .nan) := by decide +kernel

example : (parse (.string (ascii "+275760-09-13T00:00:00.000Z"))).toOption =
    some (.number (ofNat 8640000000000000)) := by decide +kernel

example : (get .isoString (.number (ofInt (-1)))).toOption =
    some (.string (ascii "1969-12-31T23:59:59.999Z")) := by decide +kernel

example : (get .utcString (.number zero)).toOption =
    some (.string (ascii "Thu, 01 Jan 1970 00:00:00 GMT")) := by decide +kernel

example : (set .fullYear (.number .nan) [.number (ofNat 1970)]).toOption =
    some (.number zero) := by decide +kernel

example : set .month (.number .nan) [.number (ofNat 1), .bigint 2] =
    .error .typeError := rfl

end Leaner.Source.Date
