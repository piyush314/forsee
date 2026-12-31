import Atlas.SolverWidths

/-! Cost of rank computation and cached binary completion. Count rational
operations and comparisons. All tables are materialized, including each
row of a pivot update. Index operations are outside this arithmetic model. -/
namespace Atlas.Discrepancy.Ellipsoid
open Finset Matrix
variable {I P : Type*} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]

/-- A scan invariant over the two possible suffixes. It bounds the square
sums in the comparison, whether or not that branch wins. -/
def safeScan (D : Data I P) (S G : ℕ) : List I → (I → ℚ) → (P → ℚ) → Prop
  | [],x,g => (∀ i, sized S (x i)) ∧ ∀ j, sized G (g j)
  | i::s,x,g =>
      (∀ i, sized S (x i)) ∧ (∀ j, sized G (g j)) ∧
      ∀ b : ℚ, b = 0 ∨ b = 1 →
        let y := trialQ g (D.rows i) (x i) b
        sized (Fintype.card P*(G+G+1)) (∑ j, y j^2) ∧
        safeScan D S G s (Function.update x i b) y

def scanBits (n B S : ℕ) := residualBits n B S + n*(S+B+2)

omit [Fintype I] in
theorem scan_width (D : Data I P) (S B G : ℕ) (hd : encoded B D) (s : List I)
    (x : I → ℚ) (g : P → ℚ) (hx : ∀ i, sized S (x i)) (hg : ∀ j, sized G (g j)) :
    safeScan D S (G+s.length*(S+B+2)) s x g := by
  induction s generalizing x g G with
  | nil => simpa only [safeScan,List.length_nil,zero_mul,add_zero] using And.intro hx hg
  | cons i s ih =>
    rw [safeScan,List.length_cons,Nat.succ_mul]
    refine ⟨hx,fun j => sized_mono (by omega) (hg j),?_⟩
    intro b hb y
    have hb0 : sized 0 b := by rcases hb with rfl | rfl; exact zero_size _; exact size_one
    have hy (j : P) : sized (G+(S+B+2)) (y j) := by
      simp only [y,trialQ,table_eq]
      exact sized_mono (by omega) (size_add (hg j) (size_mul (size_sub hb0 (hx i)) (hd.1 i j)))
    constructor
    · refine size_sum_all _ fun j => size_sq (sized_mono ?_ (hy j))
      omega
    · have hu (l : I) : sized S (Function.update x i b l) := by
        by_cases h : l = i
        · subst l;rw [Function.update_self];exact sized_mono (Nat.zero_le S) hb0
        simpa only [Function.update_of_ne h] using hx l
      convert ih _ _ _ hu hy using 1
      omega

theorem completion_width (D : Data I P) (S B : ℕ) (hd : encoded B D)
    (x : I → ℚ) (hx : ∀ i, sized S (x i)) :
    safeScan D S (scanBits (Fintype.card I) B S) ((fractionalQ x).sort (· ≤ ·)) x
      (residualQ D x) := by
  let s := (fractionalQ x).sort (· ≤ ·)
  let H := (Fintype.card I - s.length)*(S+B+2)
  have hs : s.length ≤ Fintype.card I := by simpa only [s,length_sort] using card_le_univ (fractionalQ x)
  have hg (j : P) : sized (residualBits (Fintype.card I) B S + H) (residualQ D x j) :=
    sized_mono (Nat.le_add_right _ _) (size_residual D x B S hd hx j)
  have h := scan_width D S B _ hd s x _ hx hg
  rw [add_assoc,show H + s.length*(S+B+2) = Fintype.card I * (S+B+2)
      by unfold H;rw [← add_mul,Nat.sub_add_cancel hs]] at h
  exact h

/-- A pivot stage compares all p entries with zero and updates at most
n p entries with a quotient, product and subtraction. -/
def rankCharge (n p : ℕ) := p+3*n*p+1

def rankMeasured : List I → Data I P → ℕ × ℕ
  | [],_ => (0,0)
  | i::s,D =>
    if h : (pivotsQ D i).Nonempty then
      let z := rankMeasured s (eliminateQ D i ((pivotsQ D i).min' h))
      (z.1+1,z.2+rankCharge (Fintype.card I) (Fintype.card P))
    else
      let z := rankMeasured s D
      (z.1,z.2+Fintype.card P)

theorem rank_measured (s : List I) (D : Data I P) :
    (rankMeasured s D).1 = rankLoop s D ∧
    (rankMeasured s D).2 ≤ s.length * rankCharge (Fintype.card I) (Fintype.card P) := by
  induction s generalizing D with
  | nil => simp [rankMeasured,rankLoop]
  | cons i s ih =>
    rw [rankMeasured,rankLoop,List.length_cons,Nat.succ_mul]
    split
    · exact ⟨congrArg Nat.succ (ih _).1,Nat.add_le_add_right (ih _).2 _⟩
    exact ⟨(ih _).1,Nat.add_le_add (ih _).2 (by unfold rankCharge;omega)⟩

end Atlas.Discrepancy.Ellipsoid
