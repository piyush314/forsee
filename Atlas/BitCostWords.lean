import Atlas.BitCostCells

/-! Fixed-width long multiplication and restoring division. Each stage consumes
one input bit, from high to low. Both candidate remainders are wired to a mux.
The divisor must be positive for the usual quotient specification. Gate counts
cover all divisors, including zero on speculative paths of larger circuits. -/
namespace Atlas.Discrepancy.BitCost

def mulLoop (n x : ℕ) : ℕ → ℕ → Net ℕ
  | 0,_ => ⟨0,0⟩
  | k+1,y =>
    let prev := mulLoop n x k (y/2)
    let mask := selectWord n (lo y) x 0
    let sum := addWord (n+n+1) (pushBit prev.out false) mask.out
    ⟨sum.out,prev.gates+mask.gates+sum.gates⟩

def mulPrice (n k : ℕ) := k*(4*n+5*(n+n+1))

theorem mulLoop_spec (n k : ℕ) {x y : ℕ} (hx : x < 2^n) (hy : y < 2^k) (hk : k ≤ n) :
    (mulLoop n x k y).out = x*y ∧ (mulLoop n x k y).gates = mulPrice n k := by
  induction k generalizing y with
  | zero => have : y=0 := by rw [pow_zero] at hy; omega
            simp [mulLoop,this,mulPrice]
  | succ k ih =>
    have hi := ih (half_fits hy) (by omega)
    have hs := select_spec n (lo y) hx (by positivity : 0 < 2^n)
    have bound : x*(y/2) < 2^(n+n) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt hx ((half_fits hy).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have hb : pushBit (mulLoop n x k (y/2)).out false < 2^(n+n+1) := by
      rw [pushBit,hi.1,pow_succ]
      simp only [Bool.toNat_false];omega
    have hm : (selectWord n (lo y) x 0).out < 2^(n+n+1) := by
      rw [hs.1]
      split
      · exact hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      positivity
    have ha := add_spec _ hb hm
    rw [mulLoop]
    dsimp only
    rw [ha.1,ha.2,hi.1,hi.2,hs.1,hs.2,pushBit,Bool.toNat_false]
    constructor
    · conv => rhs; rw [← split_word y]
      cases lo y <;> simp <;> ring
    unfold mulPrice
    ring

def mulWord (n x y : ℕ) := mulLoop n x n y

theorem mul_spec (n : ℕ) {x y : ℕ} (hx : x < 2^n) (hy : y < 2^n) :
    (mulWord n x y).out = x*y ∧ (mulWord n x y).gates = mulPrice n n :=
  mulLoop_spec n n hx hy le_rfl

def divLoop (n d : ℕ) : ℕ → ℕ → Net (ℕ × ℕ)
  | 0,_ => ⟨(0,0),0⟩
  | k+1,x =>
    let prev := divLoop n d k (x/2)
    let t := pushBit prev.out.2 (lo x)
    let diff := subWord (n+1) t d
    let qbit := bn diff.out.2
    let rem := selectWord (n+1) diff.out.2 t diff.out.1
    ⟨(pushBit prev.out.1 qbit.out,rem.out),prev.gates+diff.gates+qbit.gates+rem.gates⟩

def divPrice (n k : ℕ) := k*(7*(n+1)+1+4*(n+1))

theorem div_increment {x d t : ℕ} (hp : 0 < d)
    (ht : t = pushBit ((x/2)%d) (lo x)) :
    (pushBit ((x/2)/d) (!decide (t<d)), if t<d then t else t-d) = (x/d,x%d) := by
  have h0 := Nat.div_add_mod (x/2) d
  have h1 := split_word x
  have h2 := Nat.mod_lt (x/2) hp
  have h3 : (lo x).toNat ≤ 1 := by cases lo x <;> decide
  unfold pushBit at ht ⊢
  symm
  apply Prod.ext
  · by_cases h : t < d
    · simpa only [h,decide_true, Bool.not_true, Bool.toNat_false,Nat.add_zero] using
        ((Nat.div_mod_unique (a:=x) (c:=t) (d:=2*((x/2)/d)) hp).2
          ⟨by nlinarith only [h0,h1,ht],h⟩).1
    simpa only [h,decide_false, Bool.not_false,Bool.toNat_true] using
      ((Nat.div_mod_unique (a:=x) (c:=t-d) (d:=2*((x/2)/d)+1) hp).2
        ⟨by nlinarith only [h0,h1,ht,Nat.sub_add_cancel (by omega : d ≤ t)],by omega⟩).1
  · dsimp only
    split
    · next h => exact ((Nat.div_mod_unique (a:=x) (c:=t) (d:=2*((x/2)/d)) hp).2
          ⟨by nlinarith only [h0,h1,ht],h⟩).2
    · next h => exact ((Nat.div_mod_unique (a:=x) (c:=t-d) (d:=2*((x/2)/d)+1) hp).2
        ⟨by nlinarith only [h0,h1,ht,Nat.sub_add_cancel (by omega : d ≤ t)],by omega⟩).2

theorem divLoop_spec (n k : ℕ) {d x : ℕ} (hd : d < 2^n) (hx : x < 2^k) (hk : k ≤ n) :
    (0 < d → (divLoop n d k x).out = (x/d,x%d)) ∧
    (divLoop n d k x).out.2 < 2^k ∧ (divLoop n d k x).gates = divPrice n k := by
  induction k generalizing x with
  | zero =>
    have e : x=0 := by rw [pow_zero] at hx; omega
    simp [divLoop,e,divPrice]
  | succ k ih =>
    obtain ⟨hi,hb,hg⟩ := ih (half_fits hx) (by omega)
    let t := pushBit (divLoop n d k (x/2)).out.2 (lo x)
    have hs : t < 2^(k+1) := by
      have hbit : (lo x).toNat ≤ 1 := by cases lo x <;> decide
      unfold t pushBit;rw [pow_succ];omega
    have ht : t < 2^(n+1) := hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨hb',hc,he,g⟩ := sub_spec (n+1) ht
      (hd.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    obtain ⟨hs',g'⟩ := select_spec _ (subWord (n+1) t d).out.2 ht hb'
    rw [divLoop]
    dsimp only [bn]
    rw [hs',g',g,hg,hc]
    simp only [decide_eq_true_eq]
    refine ⟨?_,?_,?_⟩
    · intro hp
      rw [show (divLoop n d k (x/2)).out.1 = (x/2)/d from congrArg Prod.fst (hi hp)]
      have hh := div_increment (x:=x) (d:=d) (t:=t) hp (by simp only [t,hi hp])
      split_ifs at hh ⊢ with h
      · exact hh
      rw [he (by omega)]
      exact hh
    · split
      · exact hs
      · next h => rw [he (by omega)]; omega
    · unfold divPrice;ring

def divWord (n x d : ℕ) := divLoop n d n x

theorem div_spec (n : ℕ) {x d : ℕ} (hx : x < 2^n) (hd : d < 2^n) (hp : 0 < d) :
    (divWord n x d).out = (x/d,x%d) ∧ (divWord n x d).gates=divPrice n n :=
  ⟨(divLoop_spec n n hd hx le_rfl).1 hp,(divLoop_spec n n hd hx le_rfl).2.2⟩

end Atlas.Discrepancy.BitCost
