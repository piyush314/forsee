import Atlas.BitCostEuclid

/-! Root and binary logarithm by fixed-width digit recurrences. The square
root network discards two low wires for each recursive stage. The extra
leading zeros are intentional. The logarithm uses the convention log₂ 0 = 0. -/
namespace Atlas.Discrepancy.BitCost

def nextSquare (q : ℕ) := pushBit q true * pushBit q true

theorem root_digit (x : ℕ) :
    pushBit (Nat.sqrt (x/4)) (!decide (x < nextSquare (Nat.sqrt (x/4)))) = Nat.sqrt x := by
  let q := Nat.sqrt (x/4)
  have hl : 2*q ≤ Nat.sqrt x := by
    rw [Nat.le_sqrt]
    have h : q*q ≤ x/4 := Nat.sqrt_le _
    nlinarith only [h,Nat.mul_div_le x 4]
  have hu : Nat.sqrt x < 2*q+2 := by
    rw [Nat.sqrt_lt]
    have h : x/4 < (q+1)*(q+1) := Nat.lt_succ_sqrt _
    have hh : x < 4*(x/4+1) := by omega
    nlinarith only [h,hh]
  change pushBit q (!decide (x < nextSquare q)) = _
  by_cases h : x < nextSquare q
  · have h' : Nat.sqrt x < 2*q+1 := Nat.sqrt_lt.mpr h
    simp only [h,decide_true,Bool.not_true,pushBit,Bool.toNat_false];omega
  have h' : 2*q+1 ≤ Nat.sqrt x := Nat.le_sqrt.mpr (le_of_not_gt h)
  simp only [h,decide_false,Bool.not_false,pushBit,Bool.toNat_true];omega

def sqrtLoop (n : ℕ) : ℕ → ℕ → Net ℕ
  | 0,_ => ⟨0,0⟩
  | k+1,x =>
    let prev := sqrtLoop n k (x/4)
    let u := pushBit prev.out true
    let trial := mulWord (n+1) u u
    let r := subWord ((n+1)+(n+1)) x trial.out
    let z := bn r.out.2
    ⟨pushBit prev.out z.out,prev.gates+trial.gates+r.gates+z.gates⟩

def sqrtPrice (n k : ℕ) := k*(mulPrice (n+1) (n+1)+7*((n+1)+(n+1))+1)

theorem sqrtLoop_spec (n k : ℕ) {x : ℕ} (hx : x < 2^k) (hk : k ≤ n) :
    (sqrtLoop n k x).out=x.sqrt ∧ (sqrtLoop n k x).gates=sqrtPrice n k := by
  induction k generalizing x with
  | zero =>
    have h : x = 0 := by rw [pow_zero] at hx;omega
    simp [sqrtLoop,h,sqrtPrice]
  | succ k ih =>
    have hx' : x/4 < 2^k := by have := half_fits hx;omega
    have hi := ih hx' (by omega)
    let u := pushBit (x/4).sqrt true
    have hu : u < 2^(n+1) := by
      have := ((Nat.sqrt_le_self _).trans_lt hx').trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : k ≤ n))
      rw [pow_succ]
      simp only [u,pushBit,Bool.toNat_true];omega
    have hm := mul_spec _ hu hu
    have hs := sub_spec ((n+1)+(n+1))
      (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      (show u*u < 2^((n+1)+(n+1)) by rw [pow_add];exact Nat.mul_lt_mul_of_lt_of_lt hu hu)
    rw [sqrtLoop]
    dsimp only [bn]
    rw [hi.1,hi.2,hm.1,hm.2,hs.2.1,hs.2.2.2]
    exact ⟨root_digit _,by unfold sqrtPrice;ring⟩

def sqrtWord (n x : ℕ) := sqrtLoop n n x

theorem sqrt_spec (n : ℕ) {x : ℕ} (hx : x < 2^n) :
    (sqrtWord n x).out=x.sqrt ∧ (sqrtWord n x).gates=sqrtPrice n n :=
  sqrtLoop_spec n n hx le_rfl

def logLoop (n : ℕ) : ℕ → ℕ → Net ℕ
  | 0,_ => ⟨0,0⟩
  | k+1,x =>
    let prev := logLoop n k (x/2)
    let f := positiveWord n (x/2)
    let inc := addWith n prev.out 0 f.out
    ⟨inc.out,prev.gates+f.gates+inc.gates⟩

def logPrice (n k : ℕ) := k*(7*n+5*n)

theorem log_digit (x : ℕ) :
    (x/2).log2 + 0 + (decide (0<x/2)).toNat = x.log2 := by
  rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  by_cases h : 2 ≤ x
  · rw [Nat.log_of_one_lt_of_le (by decide) h]
    simp [show 0<x/2 by omega]
  rw [Nat.log_of_lt (by omega : x < 2),show x/2 = 0 by omega]
  simp

theorem logLoop_spec (n k : ℕ) {x : ℕ} (hx : x < 2^k) (hk : k ≤ n) :
    (logLoop n k x).out = x.log2 ∧ (logLoop n k x).gates = logPrice n k := by
  induction k generalizing x with
  | zero =>
    have h : x = 0 := by rw [pow_zero] at hx;omega
    simp [logLoop,h,logPrice]
  | succ k ih =>
    have hi := ih (half_fits hx) (by omega)
    have h := (half_fits hx).trans_le (Nat.pow_le_pow_right (by decide) (by omega : k ≤ n))
    have hf := positive_spec n h
    have ha := addWith_spec _ ((Nat.log2_le_self _).trans_lt h)
      (by positivity : 0 < 2^n) (decide (0<x/2))
    rw [logLoop]
    dsimp only
    rw [hi.1,hi.2,hf.1,hf.2,ha.1,ha.2]
    exact ⟨log_digit _,by unfold logPrice;ring⟩

def logWord (n x : ℕ) := logLoop n n x

theorem log_spec (n : ℕ) {x : ℕ} (hx : x < 2^n) :
    (logWord n x).out = x.log2 ∧ (logWord n x).gates = logPrice n n :=
  logLoop_spec n n hx le_rfl

end Atlas.Discrepancy.BitCost
