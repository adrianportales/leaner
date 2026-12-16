// Reviewed requests, independent of the declarations the replay actually finds.
// The statements use JS.Number's vocabulary and are elaborated without importing
// any of the three example proof modules.
const requests = {
  Proofs: {
    'Quota.grant_bounds': '∀ a r : Int, 0 ≤ a → 0 ≤ Quota.grant a r ∧ Quota.grant a r ≤ a',
    'Quota.allocate_bounds': '∀ (a : Int) (rs : List Quota.Request), 0 ≤ a → 0 ≤ Quota.allocate a rs ∧ Quota.allocate a rs ≤ a',
  },
  NumberProofs: {
    'Numbers.difference_at_max_safe': 'Numbers.difference (ofInt 9007199254740991) = ofInt 1',
    'Numbers.difference_safe': '∀ n : Int, Safe n → Safe (n + 2) → Numbers.difference (ofInt n) = ofInt 2',
    'Numbers.selfEqual_iff': '∀ x : JS.Number, Numbers.selfEqual x = true ↔ x.isNaN = false',
    'Numbers.sameZero_iff': '∀ x : JS.Number, Numbers.sameZero x = true ↔ x = negZero',
  },
  VSCodeProofs: {
    'VSCode.toUint8_spec': '∀ x : JS.Number, VSCode.toUint8 x = ofInt (if x = posInf then 255 else max 0 (min 255 x.truncInt))',
    'VSCode.toUint8_range': '∀ x : JS.Number, ∃ n : Int, 0 ≤ n ∧ n ≤ 255 ∧ VSCode.toUint8 x = ofInt n',
    'VSCode.toUint8_fixed': '∀ n : Int, 0 ≤ n → n ≤ 255 → VSCode.toUint8 (ofInt n) = ofInt n',
    'VSCode.toUint8_idempotent': '∀ x : JS.Number, VSCode.toUint8 (VSCode.toUint8 x) = VSCode.toUint8 x',
    'VSCode.toUint32_negative_iff': '∀ x : JS.Number, lt (VSCode.toUint32 x) zero = true ↔ le (ofInt 2147483648) x = true ∧ le x (ofInt 4294967295) = true',
    'VSCode.toUint32_upper_half': '∀ n : Int, 2147483648 ≤ n → n ≤ 4294967295 → VSCode.toUint32 (ofInt n) = ofInt (n - 4294967296)',
    'VSCode.toUint32_not_idempotent': 'VSCode.toUint32 (VSCode.toUint32 (ofInt 2147483648)) ≠ VSCode.toUint32 (ofInt 2147483648)',
  },
  'Leaner.Runtime.Bitwise': {
    toUint32_lt: '∀ x : JS.Number, toUint32 x < 2^32',
    toInt32_bounds: '∀ x : JS.Number, -(2^31) ≤ toInt32 x ∧ toInt32 x < 2^31',
    toInt32_of_bounds: '∀ x : JS.Number, -(2^31) ≤ truncInt x → truncInt x < 2^31 → toInt32 x = truncInt x',
    bitAnd_self: '∀ x : JS.Number, bitAnd x x = ofInt (toInt32 x)',
    bitOr_self: '∀ x : JS.Number, bitOr x x = ofInt (toInt32 x)',
    bitXor_self: '∀ x : JS.Number, bitXor x x = ofInt 0',
  },
  'Leaner.Theorems.Encoding': {
    ofInt_eq_roundUnits: '∀ i : Int, ofInt i = roundUnits (decide (i < 0)) (i.natAbs * scale) 1',
    ofInt_encoding: '∀ i : Int, i.natAbs < 2^53 → ∃ m : Fin 0x7ff0000000000000, ofInt i = .finite (decide (i < 0)) m ∧ units m.val = i.natAbs * scale',
    truncInt_ofInt: '∀ i : Int, i.natAbs < 2^53 → truncInt (ofInt i) = i',
  },
  'Leaner.Theorems.Int32': {
    toInt32_upper_half: '∀ x : JS.Number, 2^31 ≤ truncInt x → truncInt x < 2^32 → toInt32 x = truncInt x - 2^32',
    bitOr_zero: '∀ x : JS.Number, bitOr x zero = ofInt (toInt32 x)',
    toInt32_ofInt: '∀ i : Int, -(2^31) ≤ i → i < 2^31 → toInt32 (ofInt i) = i',
  },
  'Leaner.Theorems.Integers': {
    add_ofInt: '∀ a b : Int, Safe a → Safe b → add (ofInt a) (ofInt b) = ofInt (a + b)',
    sub_ofInt: '∀ a b : Int, Safe a → Safe b → sub (ofInt a) (ofInt b) = ofInt (a - b)',
    add_exact: '∀ a b : Int, Safe a → Safe b → Safe (a + b) → truncInt (add (ofInt a) (ofInt b)) = a + b',
    sub_exact: '∀ a b : Int, Safe a → Safe b → Safe (a - b) → truncInt (sub (ofInt a) (ofInt b)) = a - b',
    mul_ofInt: '∀ a b : Int, Safe a → Safe b → a * b ≠ 0 → mul (ofInt a) (ofInt b) = ofInt (a * b)',
    mul_exact: '∀ a b : Int, Safe a → Safe b → Safe (a * b) → truncInt (mul (ofInt a) (ofInt b)) = a * b',
  },
  'Leaner.Theorems.Number': {
    ofBits_toBits: '∀ x : JS.Number, ofBits (toBits x) = x',
    toBits_injective: '∀ {x y : JS.Number}, toBits x = toBits y → x = y',
    neg_neg: '∀ x : JS.Number, neg (neg x) = x',
    isNaN_neg: '∀ x : JS.Number, isNaN (neg x) = isNaN x',
    neg_zero: 'neg zero = negZero',
    neg_negZero: 'neg negZero = zero',
    strictEq_self: '∀ x : JS.Number, strictEq x x = !x.isNaN',
    sameValue_self: '∀ x : JS.Number, sameValue x x = true',
    sameValue_iff: '∀ {x y : JS.Number}, sameValue x y = true ↔ x = y',
    strictEq_zeros: 'strictEq zero negZero = true',
    sameValue_zeros: 'sameValue zero negZero = false',
    strictEq_nan: '∀ x : JS.Number, strictEq x .nan = false',
    lt_self: '∀ x : JS.Number, lt x x = false',
    le_self: '∀ x : JS.Number, le x x = !x.isNaN',
    add_nan: '∀ x : JS.Number, add x .nan = .nan',
    nan_add: '∀ x : JS.Number, add .nan x = .nan',
    add_comm: '∀ x y : JS.Number, add x y = add y x',
    sub_self: '∀ x : JS.Number, x.isFinite = true → sub x x = zero',
  },
  'Leaner.Theorems.Order': {
    units_mono: '∀ {a b : Nat}, a ≤ b → units a ≤ units b',
    truncInt_mono: '∀ x y : JS.Number, le x y = true → isFinite x = true → isFinite y = true → truncInt x ≤ truncInt y',
    isFinite_ofInt: '∀ a : Int, Safe a → isFinite (ofInt a) = true',
    isNaN_ofInt: '∀ a : Int, Safe a → isNaN (ofInt a) = false',
    orderKey_ofInt_le_iff: '∀ a b : Int, Safe a → Safe b → ((ofInt a).orderKey ≤ (ofInt b).orderKey ↔ a ≤ b)',
    lt_ofInt: '∀ a b : Int, Safe a → Safe b → lt (ofInt a) (ofInt b) = decide (a < b)',
    gt_ofInt: '∀ a b : Int, Safe a → Safe b → gt (ofInt a) (ofInt b) = decide (a > b)',
  },
  'Leaner.Theorems.Rounding': {
    pow2_eq: '∀ n : Nat, pow2 n = 2 ^ n',
    topBit_eq_log2: '∀ k n : Nat, n < pow2 (pow2 k) → topBit k n = n.log2',
    roundEven_mul: '∀ m d : Nat, 0 < d → roundEven (m * d) d = m',
    roundEven_tie: '∀ n d : Nat, 2 * (n % d) = d → roundEven n d % 2 = 0',
    roundEven_nearest: '∀ n d : Nat, 0 < d → 2 * (d * roundEven n d) ≤ 2 * n + d ∧ 2 * n ≤ 2 * (d * roundEven n d) + d',
    roundEven_cancel: '∀ n d k : Nat, 0 < k → roundEven (k * n) (k * d) = roundEven n d',
    roundUnits_cancel: '∀ (s : Bool) (n k : Nat), 0 < k → roundUnits s (k * n) k = roundUnits s n 1',
  },
};

export const claims = Object.entries(requests).flatMap(([module, group]) =>
  Object.entries(group).map(([id, statement]) => ({
    name: module.startsWith('Leaner.') ? 'JS.Number.' + id : id,
    module, statement,
  })));

export const challenge = [
  'import Quota', 'import Numbers', 'import VSCodeUInt', 'import Leaner.Theorems',
  'set_option autoImplicit false', 'open JS.Number',
  ...claims.map(({ name, statement }) => `def Expected.${name} : Prop := ${statement}`), '',
].join('\n');
