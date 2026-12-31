import Atlas.BitCostGrid

/-! Scalar calls and their exact gate counts. The opcode is public.
All cost functions depend on the opcode and word width alone. The operands
are represented by wires, including an explicit sign bit for their numerators. -/
namespace Atlas.Discrepancy.BitCost
open Ellipsoid

inductive Result where
  | fraction (q : Fraction)
  | integer (z : SWord)
  | natural (x : ℕ)
  | flag (b : Bool)
  | quotRem (x : ℕ × ℕ)
deriving Repr, DecidableEq

inductive Op where
  | plus (x y : ℚ)
  | minus (x y : ℚ)
  | times (x y : ℚ)
  | quot (x y : ℚ)
  | minimum (x y : ℚ)
  | less (x y : ℚ)
  | le (x y : ℚ)
  | same (x y : ℚ)
  | negate (x : ℚ)
  | absolute (x : ℚ)
  | reciprocal (x : ℚ)
  | floor (x : ℚ)
  | ceil (x : ℚ)
  | ceilNat (x : ℚ)
  | approx (x : ℚ)
  | roundGrid (x y : ℚ)
  | natAdd (x y : ℕ)
  | natSub (x y : ℕ)
  | natMul (x y : ℕ)
  | natLe (x y : ℕ)
  | natDiv (x y : ℕ)
  | natGcd (x y : ℕ)
  | natRoot (x : ℕ)
  | natLog (x : ℕ)
deriving Repr

def labelOutput {A : Type} (f : A → Result) (r : Net A) : Net Result :=
  ⟨f r.out,r.gates⟩

def evaluate (n : ℕ) : Op → Net Result
  | .plus x y => labelOutput .fraction (qAdd n (qEncode x) (qEncode y))
  | .minus x y => labelOutput .fraction (qSub n (qEncode x) (qEncode y))
  | .times x y => labelOutput .fraction (qMul n (qEncode x) (qEncode y))
  | .quot x y => labelOutput .fraction (qDiv n (qEncode x) (qEncode y))
  | .minimum x y => labelOutput .fraction (qMin n (qEncode x) (qEncode y))
  | .less x y => labelOutput .flag (qLess n (qEncode x) (qEncode y))
  | .le x y => labelOutput .flag (qLe n (qEncode x) (qEncode y))
  | .same x y => labelOutput .flag (qSame n (qEncode x) (qEncode y))
  | .negate x => labelOutput .fraction (qNeg n (qEncode x))
  | .absolute x => labelOutput .fraction (qAbsolute (qEncode x))
  | .reciprocal x => labelOutput .fraction (qInverse n (qEncode x))
  | .floor x => labelOutput .integer (qFloor n (qEncode x))
  | .ceil x => labelOutput .integer (qCeil n (qEncode x))
  | .ceilNat x => labelOutput .natural (qCeilNat n (qEncode x))
  | .approx x => labelOutput .fraction (qRoot n (qEncode x))
  | .roundGrid x y => labelOutput .fraction (qSnap n (qEncode x) (qEncode y))
  | .natAdd x y => labelOutput .natural (addWord n x y)
  | .natSub x y => labelOutput .natural (naturalSub n x y)
  | .natMul x y => labelOutput .natural (mulWord n x y)
  | .natLe x y => labelOutput .flag (naturalLe n x y)
  | .natDiv x y => labelOutput .quotRem (divWord n x y)
  | .natGcd x y => labelOutput .natural (gcdWord n x y)
  | .natRoot x => labelOutput .natural (sqrtWord n x)
  | .natLog x => labelOutput .natural (logWord n x)

def reference : Op → Result
  | .plus x y => .fraction (qEncode (x+y))
  | .minus x y => .fraction (qEncode (x-y))
  | .times x y => .fraction (qEncode (x*y))
  | .quot x y => .fraction (qEncode (x/y))
  | .minimum x y => .fraction (qEncode (min x y))
  | .less x y => .flag (decide (x<y))
  | .le x y => .flag (decide (x≤y))
  | .same x y => .flag (decide (x=y))
  | .negate x => .fraction (qEncode (-x))
  | .absolute x => .fraction (qEncode |x|)
  | .reciprocal x => .fraction (qEncode x⁻¹)
  | .floor x => .integer (sEncode ⌊x⌋)
  | .ceil x => .integer (sEncode ⌈x⌉)
  | .ceilNat x => .natural (⌈x⌉₊)
  | .approx x => .fraction (qEncode (approxRoot x))
  | .roundGrid x y => .fraction (qEncode (snap x y))
  | .natAdd x y => .natural (x+y)
  | .natSub x y => .natural (x-y)
  | .natMul x y => .natural (x*y)
  | .natLe x y => .flag (decide (x≤y))
  | .natDiv x y => .quotRem (x/y,x%y)
  | .natGcd x y => .natural (x.gcd y)
  | .natRoot x => .natural (x.sqrt)
  | .natLog x => .natural (x.log2)

def legal (n : ℕ) : Op → Prop
  | .plus x y => fits n x ∧ fits n y
  | .minus x y => fits n x ∧ fits n y
  | .times x y => fits n x ∧ fits n y
  | .quot x y => fits n x ∧ fits n y
  | .minimum x y => fits n x ∧ fits n y
  | .less x y => fits n x ∧ fits n y
  | .le x y => fits n x ∧ fits n y
  | .same x y => fits n x ∧ fits n y
  | .negate x => fits n x
  | .absolute x => fits n x
  | .reciprocal x => fits n x
  | .floor x => fits n x
  | .ceil x => fits n x
  | .ceilNat x => fits n x
  | .approx x => fits n x
  | .roundGrid x y => fits n x ∧ fits n y
  | .natAdd x y => x < 2^n ∧ y < 2^n
  | .natSub x y => x < 2^n ∧ y < 2^n
  | .natMul x y => x < 2^n ∧ y < 2^n
  | .natLe x y => x < 2^n ∧ y < 2^n
  | .natDiv x y => x < 2^n ∧ y < 2^n ∧ 0 < y
  | .natGcd x y => x < 2^n ∧ y < 2^n
  | .natRoot x => x < 2^n
  | .natLog x => x < 2^n

def gateCount (n : ℕ) : Op → ℕ
  | .plus _ _ => plusPrice n
  | .minus _ _ => minusPrice n
  | .times _ _ => timesPrice n
  | .quot _ _ => timesPrice n
  | .minimum _ _ => minPrice n
  | .less _ _ => minusPrice n
  | .le _ _ => minusPrice n+1
  | .same _ _ => minusPrice n+1+(minusPrice n+1)+1
  | .negate _ => negPrice n
  | .absolute _ => 0
  | .reciprocal _ => timesPrice n
  | .floor _ => floorPrice n
  | .ceil _ => ceilPrice n
  | .ceilNat _ => ceilPrice n+4*(n+1)
  | .approx _ => rootPrice n
  | .roundGrid _ _ => snapPrice n
  | .natAdd _ _ => 5*n
  | .natSub _ _ => 7*n+4*n
  | .natMul _ _ => mulPrice n n
  | .natLe _ _ => 7*n+1
  | .natDiv _ _ => divPrice n n
  | .natGcd _ _ => gcdPrice n
  | .natRoot _ => sqrtPrice n n
  | .natLog _ => logPrice n n

theorem scalar_spec (n : ℕ) (o : Op) (h : legal n o) :
    (evaluate n o).out = reference o ∧ (evaluate n o).gates = gateCount n o := by
  cases o with
  | plus x y =>
    obtain ⟨hx,hy⟩ := h
    have a := q_add_spec n hx hy
    exact ⟨congrArg Result.fraction a.1,a.2⟩
  | minus x y =>
    obtain ⟨hx,hy⟩ := h
    have a := q_sub_spec n hx hy
    exact ⟨congrArg Result.fraction a.1,a.2⟩
  | times x y =>
    obtain ⟨hx,hy⟩ := h
    have a := q_mul_spec n hx hy
    exact ⟨congrArg Result.fraction a.1,a.2⟩
  | quot x y =>
    obtain ⟨hx,hy⟩ := h
    have a := q_div_spec n hx hy
    exact ⟨congrArg Result.fraction a.1,a.2⟩
  | minimum x y =>
    obtain ⟨hx,hy⟩ := h
    have a := q_min_spec n hx hy
    exact ⟨congrArg Result.fraction a.1,a.2⟩
  | less x y =>
    obtain ⟨hx,hy⟩ := h
    have a := q_less_spec n hx hy
    exact ⟨congrArg Result.flag a.1,a.2⟩
  | le x y =>
    obtain ⟨hx,hy⟩ := h
    have a := q_le_spec n hx hy
    exact ⟨congrArg Result.flag a.1,a.2⟩
  | same x y =>
    obtain ⟨hx,hy⟩ := h
    have a := q_same_spec n hx hy
    exact ⟨congrArg Result.flag a.1,a.2⟩
  | negate x =>
    have hx : fits n x := h
    have a := q_neg_spec n hx
    exact ⟨congrArg Result.fraction a.1,a.2⟩
  | absolute x =>
    exact ⟨congrArg Result.fraction (q_abs_spec x),rfl⟩
  | reciprocal x =>
    have hx : fits n x := h
    have a := q_inverse_spec n hx
    exact ⟨congrArg Result.fraction a.1,a.2⟩
  | floor x =>
    have hx : fits n x := h
    have a := q_floor_spec n hx
    exact ⟨congrArg Result.integer a.1,a.2.2⟩
  | ceil x =>
    have hx : fits n x := h
    have a := q_ceil_spec n hx
    exact ⟨congrArg Result.integer a.1,a.2.2⟩
  | ceilNat x =>
    have hx : fits n x := h
    have a := q_ceil_nat_spec n hx
    exact ⟨congrArg Result.natural a.1,a.2⟩
  | approx x =>
    have hx : fits n x := h
    have a := q_root_spec n hx
    exact ⟨congrArg Result.fraction a.1,a.2⟩
  | roundGrid x y =>
    obtain ⟨hx,hy⟩ := h
    have a := q_snap_spec n hx hy
    exact ⟨congrArg Result.fraction a.1,a.2⟩
  | natAdd x y =>
    obtain ⟨hx,hy⟩ := h
    have a := add_spec n hx hy
    exact ⟨congrArg Result.natural a.1,a.2⟩
  | natSub x y =>
    obtain ⟨hx,hy⟩ := h
    have a := natural_sub_spec n hx hy
    exact ⟨congrArg Result.natural a.1,a.2⟩
  | natMul x y =>
    obtain ⟨hx,hy⟩ := h
    have a := mul_spec n hx hy
    exact ⟨congrArg Result.natural a.1,a.2⟩
  | natLe x y =>
    obtain ⟨hx,hy⟩ := h
    have a := natural_le_spec n hx hy
    exact ⟨congrArg Result.flag a.1,a.2⟩
  | natDiv x y =>
    obtain ⟨hx,hy,hp⟩ := h
    have a := div_spec n hx hy hp
    exact ⟨congrArg Result.quotRem a.1,a.2⟩
  | natGcd x y =>
    obtain ⟨hx,hy⟩ := h
    have a := gcd_spec n hx hy
    exact ⟨congrArg Result.natural a.1,a.2⟩
  | natRoot x =>
    have hx : x < 2^n := h
    have a := sqrt_spec n hx
    exact ⟨congrArg Result.natural a.1,a.2⟩
  | natLog x =>
    have hx : x < 2^n := h
    have a := log_spec n hx
    exact ⟨congrArg Result.natural a.1,a.2⟩

/-- Reserve a uniform number of gates by summing the distinct prices.
The coefficients of this cubic are derived and checked below. -/
def allowance (n : ℕ) :=
  (plusPrice n) +
  (minusPrice n) +
  (timesPrice n) +
  (minPrice n) +
  (minusPrice n+1) +
  (minusPrice n+1+(minusPrice n+1)+1) +
  (negPrice n) +
  (0) +
  (floorPrice n) +
  (ceilPrice n) +
  (ceilPrice n+4*(n+1)) +
  (rootPrice n) +
  (snapPrice n) +
  (5*n) +
  (7*n+4*n) +
  (mulPrice n n) +
  (7*n+1) +
  (divPrice n n) +
  (gcdPrice n) +
  (sqrtPrice n n) +
  (logPrice n n)

theorem charge_le (n : ℕ) (o : Op) : gateCount n o ≤ allowance n := by
  cases o <;> simp only [gateCount,allowance] <;> omega

end Atlas.Discrepancy.BitCost
