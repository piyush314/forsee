import Atlas.BitCostWords

/-! One Euclidean step uses restoring division plus three conditional
operations. The two muxes freeze the terminal state, including gcd(0,0).
Unroll two steps for each input bit. -/
namespace Atlas.Discrepancy.BitCost

def positiveWord (n x : ℕ) : Net Bool :=
  let z := subWord n 0 x
  ⟨z.out.2,z.gates⟩

theorem positive_spec (n : ℕ) {x : ℕ} (hx : x < 2^n) :
    (positiveWord n x).out = decide (0<x) ∧ (positiveWord n x).gates=7*n :=
  let h := sub_spec n (by positivity : 0 < 2^n) hx
  ⟨h.2.1,h.2.2.2⟩

def euclidStep (n : ℕ) (ab : ℕ × ℕ) : Net (ℕ × ℕ) :=
  let d := divWord n ab.1 ab.2
  let f := positiveWord n ab.2
  let a := selectWord n f.out ab.2 ab.1
  let b := selectWord n f.out d.out.2 0
  ⟨(a.out,b.out),d.gates+f.gates+a.gates+b.gates⟩

def stepPrice (n : ℕ) := divPrice n n + 7*n + 4*n + 4*n

def eStep (ab : ℕ × ℕ) : ℕ × ℕ :=
  if 0 < ab.2 then (ab.2,ab.1 % ab.2) else ab

theorem euclid_step_spec (n : ℕ) (ab : ℕ × ℕ) (ha : ab.1 < 2^n) (hb : ab.2 < 2^n) :
    (euclidStep n ab).out = eStep ab ∧ (euclidStep n ab).gates = stepPrice n := by
  obtain ⟨h,h',hg⟩ := divLoop_spec n n hb ha le_rfl
  obtain ⟨hf,hf'⟩ := positive_spec n hb
  obtain ⟨hs,hs'⟩ := select_spec n (positiveWord n ab.2).out hb ha
  obtain ⟨ht,ht'⟩ := select_spec n (positiveWord n ab.2).out h' (by positivity : 0 < 2^n)
  unfold euclidStep divWord
  dsimp only
  rw [hs,hs',ht,ht',hf,hf',hg]
  by_cases hp : 0 < ab.2
  · simp [eStep,hp,h hp,stepPrice]
  · simp [eStep,hp,stepPrice,show ab.2=0 by omega,Prod.ext_iff]

theorem step_fits (n : ℕ) (ab : ℕ × ℕ) (ha : ab.1 < 2^n) (hb : ab.2 < 2^n) :
    (eStep ab).1 < 2^n ∧ (eStep ab).2 < 2^n := by
  unfold eStep
  split
  · exact ⟨hb,Nat.mod_lt_of_lt ha⟩
  exact ⟨ha,hb⟩

theorem step_gcd (ab : ℕ × ℕ) :
    Nat.gcd (eStep ab).1 (eStep ab).2 = Nat.gcd ab.1 ab.2 := by
  unfold eStep
  split
  · dsimp
    rw [Nat.gcd_comm ab.1,Nat.gcd_rec ab.2 ab.1,Nat.gcd_comm]
  rfl

theorem step_halving (ab : ℕ × ℕ) : 2*(eStep (eStep ab)).2 ≤ ab.2 := by
  rcases ab with ⟨a,b⟩
  by_cases hp : 0 < b
  · let r := a%b
    have hr : r < b := Nat.mod_lt a hp
    have e : eStep (a,b) = (b,r) := if_pos hp
    rw [e]
    by_cases hp' : 0 < r
    · rw [show eStep (b,r) = (r,b%r) from if_pos hp']
      dsimp
      by_cases small : 2*r ≤ b
      · have := Nat.mod_lt b hp';omega
      rw [Nat.mod_eq_sub_mod hr.le,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [show eStep (b,r) = (b,r) from if_neg hp']
    dsimp;omega
  simp [show b = 0 by omega,eStep]

def gcdLoop (n : ℕ) : ℕ → (ℕ × ℕ) → Net ℕ
  | 0,ab => ⟨ab.1,0⟩
  | k+1,ab =>
    let p := euclidStep n ab
    let q := euclidStep n p.out
    let g := gcdLoop n k q.out
    ⟨g.out,g.gates+p.gates+q.gates⟩

theorem gcdLoop_spec (n k : ℕ) (ab : ℕ × ℕ)
    (ha : ab.1 < 2^n) (hb : ab.2 < 2^n) (hk : ab.2 < 2^k) :
    (gcdLoop n k ab).out = ab.1.gcd ab.2 ∧ (gcdLoop n k ab).gates = k*(stepPrice n + stepPrice n) := by
  induction k generalizing ab with
  | zero =>
    have : ab.2=0 := by rw [pow_zero] at hk;omega
    simp [gcdLoop,this]
  | succ k ih =>
    obtain ⟨ha',hb'⟩ := step_fits n ab ha hb
    obtain ⟨ha'',hb''⟩ := step_fits n _ ha' hb'
    have h := ih _ ha'' hb'' (by have := step_halving ab;rw [pow_succ] at hk;omega)
    have h1 := euclid_step_spec n ab ha hb
    have h2 := euclid_step_spec n _ ha' hb'
    simp only [gcdLoop,h1.1,h2.1,h.1,step_gcd,h.2,h1.2,h2.2,true_and]
    ring

def gcdWord (n a b : ℕ) := gcdLoop n n (a,b)
def gcdPrice (n : ℕ) := n*(stepPrice n + stepPrice n)

theorem gcd_spec (n : ℕ) {a b : ℕ} (ha : a < 2^n) (hb : b < 2^n) :
    (gcdWord n a b).out = a.gcd b ∧ (gcdWord n a b).gates = gcdPrice n :=
  gcdLoop_spec n n (a,b) ha hb hb

end Atlas.Discrepancy.BitCost
