import Atlas.BitCostRoots
/-! Sign-magnitude computations. The sign flag of an internal zero may take
either value. The output normalization stage clears negative zero. -/
namespace Atlas.Discrepancy.BitCost

structure SWord where
  neg : Bool
  mag : ℕ
deriving Repr, DecidableEq

def sEncode (z : ℤ) : SWord := ⟨decide (z < 0),z.natAbs⟩
def SWord.val (a : SWord) : ℤ := if a.neg then -(a.mag:ℤ) else a.mag

theorem encode_val (z : ℤ) : (sEncode z).val = z := by
  simp only [sEncode,SWord.val,decide_eq_true_eq]
  split <;> omega

theorem val_abs (x : SWord) : x.val.natAbs = x.mag := by
  unfold SWord.val;split <;> simp

theorem encode_after_sign (s : Bool) (m : ℕ) :
    sEncode (SWord.val ⟨s,m⟩) = ⟨s && decide (0<m),m⟩ := by
  cases s <;> simp [sEncode,SWord.val]

def flipSign (s : SWord) : Net SWord :=
  let b := bn s.neg
  ⟨⟨b.out,s.mag⟩,b.gates⟩

theorem flip_sign (s : SWord) : (flipSign s).out.val = -s.val := by
  cases s with
  | mk s m => cases s <;> simp [flipSign,bn,SWord.val]

/-- Compute the sum and both possible differences in parallel.
The borrow bit identifies the larger magnitude and hence the output sign. -/
def sAdd (n : ℕ) (a b : SWord) : Net SWord :=
  let s := addWord n a.mag b.mag
  let x := subWord n a.mag b.mag
  let y := subWord n b.mag a.mag
  let d := selectWord n x.out.2 y.out.1 x.out.1
  let f := bx a.neg b.neg
  let m := selectWord (n+1) f.out d.out s.out
  let z := mux x.out.2 b.neg a.neg
  ⟨⟨z.out,m.out⟩,s.gates+x.gates+y.gates+d.gates+f.gates+m.gates+z.gates⟩

def sAddPrice (n : ℕ) := 5*n+7*n+7*n+4*n+1+4*(n+1)+4

theorem s_add_spec (n : ℕ) (a b : SWord) (ha : a.mag < 2^n) (hb : b.mag < 2^n) :
    let r := sAdd n a b
    r.out.val = a.val+b.val ∧ r.out.mag < 2^(n+1) ∧ r.gates = sAddPrice n := by
  obtain ⟨hs,gs⟩ := add_spec n ha hb
  obtain ⟨hx,lx,ex,gx⟩ := sub_spec n ha hb
  obtain ⟨hy,_,ey,gy⟩ := sub_spec n hb ha
  obtain ⟨hd,gd⟩ := select_spec n (subWord n a.mag b.mag).out.2 hy hx
  have hs' : (addWord n a.mag b.mag).out < 2^(n+1) := by rw [hs,pow_succ];omega
  have hd' : (selectWord n (subWord n a.mag b.mag).out.2
      (subWord n b.mag a.mag).out.1 (subWord n a.mag b.mag).out.1).out < 2^(n+1) := by
    rw [hd,pow_succ]
    split <;> omega
  obtain ⟨hm,gm⟩ := select_spec _ (bx a.neg b.neg).out hd' hs'
  obtain ⟨hz,gz⟩ := mux_spec (subWord n a.mag b.mag).out.2 b.neg a.neg
  unfold sAdd
  dsimp only
  rw [hm,gm,hz,gz,hd,gd,hs,gs,gx,gy,lx]
  simp only [decide_eq_true_eq,bx,sAddPrice,and_true]
  by_cases h : a.mag < b.mag
  · rw [if_pos h,if_pos h,ey h.le]
    simp only [SWord.val,pow_succ]
    cases a.neg <;> cases b.neg <;> simp <;> omega
  rw [if_neg h,if_neg h,ex (le_of_not_gt h)]
  simp only [SWord.val,pow_succ]
  cases a.neg <;> cases b.neg <;> simp <;> omega

def sMul (n : ℕ) (a b : SWord) : Net SWord :=
  let m := mulWord n a.mag b.mag
  let f := bx a.neg b.neg
  ⟨⟨f.out,m.out⟩,m.gates+f.gates⟩

theorem s_mul_spec (n : ℕ) (a b : SWord) (ha : a.mag < 2^n) (hb : b.mag < 2^n) :
    let r := sMul n a b
    r.out.val = a.val*b.val ∧ r.out.mag < 2^(n+n) ∧ r.gates = mulPrice n n+1 := by
  obtain ⟨hm,hg⟩ := mul_spec _ ha hb
  simp only [sMul,bx,hm,hg,pow_add,and_true]
  refine ⟨?_,Nat.mul_lt_mul_of_lt_of_lt ha hb⟩
  simp only [SWord.val]
  cases a.neg <;> cases b.neg <;> simp

/-- Nonnegative sign header for a denominator bundle. -/
def positiveSign (x : ℕ) : SWord := ⟨false,x⟩
theorem positive_val (x : ℕ) : (positiveSign x).val = x := rfl

theorem mag_fits {x n : ℕ} (h : x ≤ 2^n) : x < 2^(n+1) := by
  rw [pow_succ]
  have : 0 < 2^n := by positivity
  omega

end Atlas.Discrepancy.BitCost
