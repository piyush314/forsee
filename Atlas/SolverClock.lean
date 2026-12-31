import Atlas.SolverComplete

/-! Work of the rational post-processing loops. The model reserves scalar
operations and comparisons for each table kernel. It excludes memory traffic
and index manipulations. Elimination and the reverse substitution cost at
most p + 3np + 2n + 2 per pivot, including the pivot test. -/
namespace Atlas.Discrepancy.Ellipsoid
open Finset
variable {I P : Type*} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]

def pivotCharge (n p : ℕ) := rankCharge n p + (2*n+2)

def gaussMeasured : List I → Data I P → (I → ℚ) × ℕ
  | [],_ => (0,0)
  | i::s,D =>
    if h : (pivotsQ D i).Nonempty then
      let j := (pivotsQ D i).min' h
      let z := gaussMeasured s (eliminateQ D i j)
      (backQ D i j (table z.1),z.2 + pivotCharge (Fintype.card I) (Fintype.card P))
    else (Function.update 0 i 1,Fintype.card P)

theorem gauss_measured (s : List I) (D : Data I P) :
    (gaussMeasured s D).1 = gaussQ s D ∧
    (gaussMeasured s D).2 ≤ s.length * pivotCharge (Fintype.card I) (Fintype.card P) := by
  induction s generalizing D with
  | nil => simp [gaussMeasured,gaussQ]
  | cons i s ih =>
    rw [gaussMeasured,gaussQ,List.length_cons,Nat.succ_mul]
    split
    · next h =>
      have z := ih (eliminateQ D i ((pivotsQ D i).min' h))
      dsimp only
      rw [z.1]
      exact ⟨rfl,Nat.add_le_add_right z.2 _⟩
    exact ⟨rfl,by unfold pivotCharge rankCharge;omega⟩

/-- Per attempt, scan the box once, orient, find both the support and
wall distance and update the vector. Include the terminating test. -/
def reduceBudget (n p : ℕ) := n * pivotCharge n p + 16*n+4

def reduceMeasured (D : Data I P) (r : ℕ) : ℕ → (I → ℚ) → (I → ℚ) × ℕ
  | 0,x => (x,0)
  | k+1,x =>
    if r < (fractionalQ x).card then
      let l := ((fractionalQ x).sort (· ≤ ·)).take (r+1)
      let h := gaussMeasured l D
      let v := table (orientQ h.1)
      let a := stepQ x v
      let z := reduceMeasured D r k (table (table (fun i => x i + a*v i)))
      (z.1,z.2+(h.2+16*Fintype.card I+4))
    else (x,2*Fintype.card I+1)

theorem reduce_measured (D : Data I P) (r k : ℕ) (x : I → ℚ) :
    (reduceMeasured D r k x).1 = reduceQ D r k x ∧
    (reduceMeasured D r k x).2 ≤ k * reduceBudget (Fintype.card I) (Fintype.card P) := by
  induction k generalizing x with
  | zero => simp [reduceMeasured,reduceQ]
  | succ k ih =>
    rw [reduceMeasured,reduceQ,Nat.succ_mul k]
    split
    · let l := ((fractionalQ x).sort (· ≤ ·)).take (r+1)
      have hl : l.length ≤ Fintype.card I := by
        simp only [l,List.length_take,length_sort]
        exact (min_le_right _ _).trans (card_le_univ _)
      have gh := (gauss_measured l D).2.trans (Nat.mul_le_mul_right _ hl)
      dsimp only
      rw [(gauss_measured l D).1]
      exact ⟨(ih _).1,Nat.add_le_add (ih _).2 (Nat.add_le_add_right
        (Nat.add_le_add_right gh _) _)⟩
    exact ⟨rfl,by unfold reduceBudget;omega⟩

/-- The residual uses 2np operations. Each of at most n trials compares
two squared norms after updating two residuals (10p+1 operations).
Two extra comparisons per entry find the fractional coordinates. -/
def scanBudget (n p : ℕ) (len : ℕ) := 2*n*p + 2*n + len*(10*p+1)

def postBudget (n p : ℕ) :=
  n * rankCharge n p + n * reduceBudget n p + scanBudget n p n

def postMeasured (D : Data I P) (x : I → ℚ) :=
  let n := Fintype.card I
  let p := Fintype.card P
  let r := rankMeasured (univ.sort (· ≤ ·)) D
  let z := reduceMeasured D r.1 n x
  let y := table z.1
  let s := (fractionalQ y).sort (· ≤ ·)
  (scanQ D s y (table (residualQ D y)),r.2+z.2+scanBudget n p s.length)

theorem post_measured (D : Data I P) (x : I → ℚ) :
    (postMeasured D x).1 = roundQ D x ∧
    (postMeasured D x).2 ≤ postBudget (Fintype.card I) (Fintype.card P) := by
  have hr := rank_measured (univ.sort (· ≤ ·)) D
  rw [length_sort,card_univ] at hr
  simp only [postMeasured,roundQ,rankQ,hr.1,(reduce_measured _ _ _ _).1]
  refine ⟨trivial,Nat.add_le_add (Nat.add_le_add hr.2 (reduce_measured _ _ _ _).2) ?_⟩
  rw [length_sort]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_univ _)) _

end Atlas.Discrepancy.Ellipsoid
