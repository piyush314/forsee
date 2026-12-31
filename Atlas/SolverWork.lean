import Atlas.SolverWidths

/-!
# Instrumented rational search

The counter reserves scalar operations for the displayed formulas, evaluated
with shared vectors, matrices, scalar tests and finite sums initialized at 0.
A rational operation, absolute value, comparison, integer square root, floor,
ceiling or binary logarithm counts as one. A power 2^k reserves k products.
The counter excludes indexing, loop control, allocations and implementation
costs inside the arithmetic primitives. The bounds on operand widths are separate.
-/
namespace Atlas.Discrepancy.Ellipsoid
variable {I P : Type*} [Fintype I] [Fintype P] [LinearOrder I]

/-- Cap, ratio, ceiling, binary length, budget arithmetic and empty-box test. -/
def boxSetupWork (n p : ℕ) := p * (2*n + 4) + 16

/-- Up to three feasibility checks, a gradient (or the boundary signs),
two candidate losses, a comparison, the gap and its comparison. -/
def boxOracleWork (n p : ℕ) :=
  6*n + (n*p*(2*n+4) + 2*n) + 2*p*(2*n+3) + 1 + 4*n + 1

/-- Grid and scaling constants, matrix-vector and dot products, upper root,
rescaling, snapped center and snapped rank-one update. -/
def boxUpdateWork (n k : ℕ) :=
  k + 8 + 2*n*n + 2*n + 5 + 2*n + 5*n + 10*n*n

def boxWork (n p T : ℕ) := boxSetupWork n p +
  T * (boxOracleWork n p + boxUpdateWork n T)

def searchMeasured (D : Data I P) (η : ℚ) :
    ℕ → ℕ → State I → (I → ℚ) → (I → ℚ) × ℕ
  | 0, _, _, best => (best,0)
  | fuel+1, k, s, best =>
    let g := table (cutQ D s.center)
    let b := table (chooseQ D (candidateQ s.center) best)
    let tests := boxOracleWork (Fintype.card I) (Fintype.card P)
    if feasibleQ s.center = true ∧ gapQ s.center g ≤ η then (b,tests)
    else
      let z := searchMeasured D η fuel (k+1) (advanceGrid k s g) b
      (z.1,tests + boxUpdateWork (Fintype.card I) k + z.2)

def boxMeasuredCore (D : Data I P) (η : ℚ) (N : ℕ) : (I → ℚ) × ℕ :=
  let n := Fintype.card I
  let setup := boxSetupWork n (Fintype.card P)
  if n = 0 then (0,setup)
  else
    let z := searchMeasured D η N 0 (initial I) 0
    (z.1,setup + z.2)

theorem searchMeasured_spec (D : Data I P) (η : ℚ) (T fuel k : ℕ)
    (s : State I) (best : I → ℚ) (hk : fuel + k ≤ T) :
    (searchMeasured D η fuel k s best).1 = search D η fuel k s best ∧
    (searchMeasured D η fuel k s best).2 ≤ fuel *
      (boxOracleWork (Fintype.card I) (Fintype.card P) + boxUpdateWork (Fintype.card I) T) := by
  induction fuel generalizing k s best with
  | zero => simp [searchMeasured,search]
  | succ fuel ih =>
    rw [searchMeasured,search,Nat.succ_mul]
    dsimp only
    split
    · exact ⟨rfl,by omega⟩
    · have h := ih (k+1) (advanceGrid k s (table (cutQ D s.center)))
        (table (chooseQ D (candidateQ s.center) best)) (by omega)
      have hl : boxUpdateWork (Fintype.card I) k ≤ boxUpdateWork (Fintype.card I) T := by
        unfold boxUpdateWork; omega
      refine ⟨h.1,?_⟩
      rw [add_comm (fuel * _)]
      exact Nat.add_le_add (Nat.add_le_add_left hl _) h.2

def boxMeasured (D : Data I P) (η : ℚ) : (I → ℚ) × ℕ :=
  boxMeasuredCore D η (iterationBudget (Fintype.card I) (precisionBits D η))

theorem measuredCore_spec (D : Data I P) (η : ℚ) (N T : ℕ) (ht : N ≤ T) :
    (boxMeasuredCore D η N).1 = (if Fintype.card I = 0 then 0 else search D η N 0 (initial I) 0) ∧
    (boxMeasuredCore D η N).2 ≤ boxWork (Fintype.card I) (Fintype.card P) T := by
  unfold boxMeasuredCore boxWork
  dsimp only
  split
  · exact ⟨rfl,Nat.le_add_right _ _⟩
  · have h := searchMeasured_spec D η T N 0 (initial I) 0 (by simpa only [Nat.add_zero] using ht)
    exact ⟨h.1,Nat.add_le_add_left (h.2.trans (Nat.mul_le_mul_right _ ht)) _⟩

theorem boxMeasured_spec (D : Data I P) (η : ℚ) (T : ℕ)
    (ht : iterationBudget (Fintype.card I) (precisionBits D η) ≤ T) :
    (boxMeasured D η).1 = boxSolve D η ∧
    (boxMeasured D η).2 ≤ boxWork (Fintype.card I) (Fintype.card P) T := by
  exact measuredCore_spec D η _ T ht

end Atlas.Discrepancy.Ellipsoid
