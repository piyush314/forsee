import Atlas.BitCostRounding

/-! Exact compound arithmetic for SolverGrid. No real square root appears
in the root evaluator. Integer-root and snap produce canonical fractions. -/
namespace Atlas.Discrepancy.BitCost
open Ellipsoid

theorem as_sized {n : ℕ} {x : ℚ} (h : fits n x) : sized n x := ⟨h.1.le,h.2.le⟩

def qRoot (n : ℕ) (x : Fraction) : Net Fraction :=
  let a := mulWord n x.1.mag x.2
  let b := sqrtWord (n+n) a.out
  let c := addWith (n+n) b.out 0 true
  let d := normalizeWord (n+n+1) (positiveSign c.out) x.2
  ⟨d.out,a.gates+b.gates+c.gates+d.gates⟩

def rootPrice (n : ℕ) :=
  mulPrice n n + sqrtPrice (n+n) (n+n) + 5*(n+n) + normalizePrice (n+n+1)

theorem q_root_spec (n : ℕ) {x : ℚ} (hx : fits n x) :
    let z := qRoot n (qEncode x)
    z.out=qEncode (approxRoot x) ∧ z.gates=rootPrice n := by
  obtain ⟨h,g⟩ := mul_spec n hx.1 hx.2
  have hw : x.num.natAbs*x.den < 2^(n+n) := by
    rw [pow_add];exact Nat.mul_lt_mul_of_lt_of_lt hx.1 hx.2
  obtain ⟨h',g'⟩ := sqrt_spec _ hw
  have hb := (Nat.sqrt_le_self _).trans_lt hw
  obtain ⟨ha,ga⟩ := addWith_spec _ hb (by positivity : 0 < 2^(n+n)) true
  have hr : (positiveSign ((x.num.natAbs*x.den).sqrt+1)).mag < 2^(n+n+1) := by
    simp only [positiveSign,pow_succ];omega
  have hd := hx.2.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n ≤ n+n+1))
  obtain ⟨hq,gq⟩ := normalize_spec _ (Nat.succ_pos _) _ _ hr hd
  simp only [qRoot,qEncode,sEncode,h,g,h',g',ha,ga,add_zero,Bool.toNat_true,hq,gq,rootPrice,
    rawValue,positive_val,Int.cast_natCast,approxRoot,and_self]

def qSnap (n : ℕ) (x y : Fraction) : Net Fraction :=
  let a := qDiv n y x
  let b := qFloor (n+n+1) a.out
  let c := qMul (n+n+2) (b.out,1) x
  ⟨c.out,a.gates+b.gates+c.gates⟩

def snapPrice (n : ℕ) := timesPrice n + floorPrice (n+n+1) + timesPrice (n+n+2)

theorem q_snap_spec (n : ℕ) {x y : ℚ} (hx : fits n x) (hy : fits n y) :
    let z := qSnap n (qEncode x) (qEncode y)
    z.out=qEncode (snap x y) ∧ z.gates=snapPrice n := by
  have ht := size_div (as_sized hy) (as_sized hx)
  obtain ⟨h,g⟩ := q_div_spec _ hy hx
  obtain ⟨e,_,p⟩ := q_floor_spec _ (guard_bit ht)
  have hg := guard_bit (size_floor ht)
  have hg' := guard_bit (sized_mono (by omega : n ≤ n+n+1) (as_sized hx))
  obtain ⟨he,gg⟩ := q_mul_spec _ hg hg'
  have eq : (sEncode ⌊y/x⌋,1) = qEncode (⌊y/x⌋ : ℚ) := by simp [qEncode]
  simp only [qSnap,h,g,e,p,eq,he,gg,snapPrice,snap,and_self]

/-- Saturating subtraction, returning zero on a borrowed high bit. -/
def naturalSub (n a b : ℕ) : Net ℕ :=
  let r := subWord n a b
  let z := selectWord n r.out.2 0 r.out.1
  ⟨z.out,r.gates+z.gates⟩

theorem natural_sub_spec (n : ℕ) {a b : ℕ} (ha : a < 2^n) (hb : b < 2^n) :
    let z := naturalSub n a b
    z.out=a-b ∧ z.gates=7*n+4*n := by
  obtain ⟨hl,h,e,g⟩ := sub_spec n ha hb
  obtain ⟨h',g'⟩ := select_spec n (subWord n a b).out.2 (by positivity : 0 < 2^n) hl
  unfold naturalSub
  dsimp only
  rw [h',g',g,h]
  by_cases hp : a < b
  · simp [hp,Nat.sub_eq_zero_of_le hp.le]
  simp [hp,e (le_of_not_gt hp)]

def naturalLe (n a b : ℕ) : Net Bool :=
  let r := subWord n b a
  let z := bn r.out.2
  ⟨z.out,r.gates+z.gates⟩

theorem natural_le_spec (n : ℕ) {a b : ℕ} (ha : a < 2^n) (hb : b < 2^n) :
    let z := naturalLe n a b
    z.out=decide (a ≤ b) ∧ z.gates=7*n+1 := by
  obtain ⟨_,h,_,g⟩ := sub_spec n hb ha
  by_cases h' : b < a
  · simp [naturalLe,h,g,bn,h',not_le.mpr h']
  simp [naturalLe,h,g,bn,h',le_of_not_gt h']

end Atlas.Discrepancy.BitCost
