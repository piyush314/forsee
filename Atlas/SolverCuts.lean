import Atlas.SolverGrid

/-! Exact separation and early termination for the affine least-squares objective. -/
namespace Atlas.Discrepancy.Ellipsoid
open Finset Matrix Real
open scoped Matrix
variable {I P : Type*} [Fintype I] [Fintype P]

structure Data (I P : Type*) where
  rows : I → P → ℚ
  bias : P → ℚ

variable (D : Data I P)

def residualQ (x : I → ℚ) (j : P) := D.bias j + ∑ i, x i * D.rows i j

def costQ (x : I → ℚ) : ℚ := ∑ j, residualQ D x j ^ 2

def gradientQ (x : I → ℚ) (i : I) : ℚ := ∑ j, 2 * residualQ D x j * D.rows i j

def boundaryQ (x : I → ℚ) (i : I) : ℚ :=
  if x i < 0 then -1 else if 1 < x i then 1 else 0

def feasibleQ (x : I → ℚ) : Bool := decide (∀ i, 0 ≤ x i ∧ x i ≤ 1)

def candidateQ (x : I → ℚ) := if feasibleQ x then x else 0

def cutQ (x : I → ℚ) := if feasibleQ x then gradientQ D x else boundaryQ x

def chooseQ (x y : I → ℚ) := if costQ D x ≤ costQ D y then x else y

/-- The exact linear minimization oracle over the unit box. -/
def gapQ (x g : I → ℚ) := ∑ i, (g i * x i - min 0 (g i))

def capQ : ℚ := ∑ j, (|D.bias j| + ∑ i, |D.rows i j|)^2

/- The entire real cube fits into the loss range [0,capQ]. -/
noncomputable section
def rowsR := Matrix.of fun i j => (D.rows i j : ℝ)
def biasR := liftV D.bias
def objective (y : I → ℝ) := loss (rowsR D) (biasR D) y

theorem objective_bound (x : I → ℝ) (hx : Box x) :
    0 ≤ objective D x ∧ objective D x ≤ (capQ D:ℝ) := by
  refine ⟨energy_nonneg _,?_⟩
  unfold objective loss energy imageVec capQ
  simp only [Rat.cast_sum,Rat.cast_add,Rat.cast_abs,Rat.cast_pow,rowsR,of_apply,biasR,liftV]
  refine sum_le_sum fun j _ => sq_le_sq.mpr ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ |(D.bias j:ℝ)| + ∑ i, |(D.rows i j:ℝ)|)]
  refine (abs_add_le _ _).trans (add_le_add le_rfl
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)))
  rw [abs_mul,abs_of_nonneg (hx i).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hx i).2

theorem lift_cost (x : I → ℚ) : (costQ D x : ℝ) = objective D (liftV x) := by
  simp only [costQ,residualQ,objective,loss,energy,imageVec,liftV,rowsR,biasR,of_apply,
    Rat.cast_sum,Rat.cast_pow,Rat.cast_add,Rat.cast_mul]

theorem first_order (x : I → ℚ) (y : I → ℝ) :
    objective D (liftV x) + liftV (gradientQ D x) ⬝ᵥ (y-liftV x) ≤ objective D y := by
  rw [← lift_cost]
  simp only [costQ,gradientQ,liftV,dotProduct,Pi.sub_apply,Rat.cast_sum,Rat.cast_pow,Rat.cast_mul,
    Rat.cast_ofNat,sum_mul]
  rw [sum_comm (f := fun i j => 2 * (residualQ D x j:ℝ) * (D.rows i j:ℝ) * (y i - (x i:ℝ))),
    ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  let w := (D.bias j:ℝ) + ∑ i, y i * (D.rows i j:ℝ)
  let v := (residualQ D x j:ℝ)
  change v^2 + (∑ i, 2*v*(D.rows i j:ℝ) * (y i - (x i:ℝ))) ≤ w^2
  have e : (∑ i, 2*v*(D.rows i j:ℝ) * (y i - (x i:ℝ))) = 2*v*(w-v) := by
    have e' : w - v = ∑ i, (D.rows i j:ℝ) * (y i - (x i:ℝ)) := by
      simp only [w,v,residualQ,Rat.cast_add,Rat.cast_sum,Rat.cast_mul,add_sub_add_left_eq_sub,
        ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e',mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  nlinarith [sq_nonneg (w-v)]

theorem gap_cert (x : I → ℚ) (y : I → ℝ) (hy : Box y) :
    objective D (liftV x) ≤ objective D y + (gapQ x (gradientQ D x) : ℝ) := by
  let g := gradientQ D x
  have e : -(liftV g ⬝ᵥ (y-liftV x)) ≤ (gapQ x g : ℝ) := by
    rw [dotProduct,← sum_neg_distrib,gapQ,Rat.cast_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [liftV,Pi.sub_apply,Rat.cast_sub,Rat.cast_mul,Rat.cast_min,Rat.cast_zero]
    rcases le_total 0 (g i:ℝ) with h|h
    · rw [min_eq_left h]
      linarith [mul_nonneg h (hy i).1]
    rw [min_eq_right h]
    linarith [mul_le_mul_of_nonpos_left (hy i).2 h]
  unfold g at e
  linarith only [e,first_order D x y]

theorem feasible_iff (x : I → ℚ) : feasibleQ x = true ↔ Box (liftV x) := by
  simp [feasibleQ,Box,liftV]
  exact_mod_cast Iff.rfl

theorem candidate_box (x : I → ℚ) : Box (liftV (candidateQ x)) := by
  unfold candidateQ
  split
  · exact (feasible_iff _).mp ‹_›
  · intro i
    simp [liftV]

theorem choose_spec (x y : I → ℚ) (hx : Box (liftV x)) (hy : Box (liftV y)) :
    let z := chooseQ D x y
    Box (liftV z) ∧ objective D (liftV z) ≤ objective D (liftV x) ∧
      objective D (liftV z) ≤ objective D (liftV y) := by
  simp only [← lift_cost,chooseQ,Rat.cast_le]
  split <;> simp_all
  linarith

theorem boundary_strict (x : I → ℚ) (hx : ¬ feasibleQ x = true) (y : I → ℝ) (hy : Box y) :
    liftV (boundaryQ x) ⬝ᵥ (y-liftV x) < 0 := by
  rw [dotProduct]
  have bound (i : I) :
      liftV (boundaryQ x) i * (y-liftV x) i ≤ 0 ∧
      (¬(0 ≤ liftV x i ∧ liftV x i ≤ 1) → liftV (boundaryQ x) i * (y-liftV x) i < 0) := by
    simp only [liftV,boundaryQ,Pi.sub_apply]
    split_ifs with hl hu
    · have a : (x i:ℝ) < 0 := by exact_mod_cast hl
      push_cast
      constructor <;> intros <;> linarith [(hy i).1]
    · have a : (1:ℝ) < x i := by exact_mod_cast hu
      push_cast
      constructor <;> intros <;> linarith [(hy i).2]
    · have a : 0 ≤ (x i:ℝ) := by exact_mod_cast le_of_not_gt hl
      have b : (x i:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hu
      simp [a,b]
  apply sum_neg' (fun i _ => (bound i).1)
  rw [feasible_iff] at hx
  obtain ⟨i,hi⟩ := not_forall.mp hx
  exact ⟨i,mem_univ i,(bound i).2 hi⟩

theorem cut_strict (x : I → ℚ) (y : I → ℝ) (hy : Box y)
    (hcost : objective D y < objective D (liftV (candidateQ x))) :
    liftV (cutQ D x) ⬝ᵥ (y-liftV x) < 0 := by
  by_cases hx : feasibleQ x = true
  · simp only [candidateQ,cutQ,if_pos hx] at *
    linarith only [first_order D x y,hcost]
  · rw [cutQ,if_neg hx]
    exact boundary_strict x hx y hy

/-- Mixing a comparator with any box point gives a cube of candidates whose
loss is within ρ times the uniform upper bound of the comparator's loss. -/
theorem mix_bound (x y : I → ℝ) (hx : Box x) (hy : Box y) (ρ : ℝ)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) :
    let z := fun i => (1-ρ)*x i + ρ*y i
    Box z ∧ objective D z ≤ objective D x + ρ*(capQ D : ℝ) := by
  intro z
  have h1 : 0 ≤ 1-ρ := sub_nonneg.mpr hr'
  constructor
  · intro i
    exact ⟨add_nonneg (mul_nonneg h1 (hx i).1) (mul_nonneg hr (hy i).1),
      (add_le_add (mul_le_mul_of_nonneg_left (hx i).2 h1)
        (mul_le_mul_of_nonneg_left (hy i).2 hr)).trans_eq (by ring)⟩
  have cv : objective D z ≤ (1-ρ)*objective D x + ρ*objective D y := by
    unfold objective loss energy
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    let v := biasR D j + imageVec (rowsR D) x j
    let w := biasR D j + imageVec (rowsR D) y j
    have e : biasR D j + imageVec (rowsR D) z j = (1-ρ)*v + ρ*w := by
      simp only [v,w,z,imageVec,add_mul, mul_add, mul_sum,sum_add_distrib,mul_assoc]
      ring
    dsimp only
    rw [e]
    change ((1-ρ)*v+ρ*w)^2 ≤ (1-ρ)*v^2 + ρ*w^2
    linarith only [mul_nonneg (mul_nonneg hr h1) (sq_nonneg (v-w))]
  linarith only [cv,mul_le_mul_of_nonneg_left (objective_bound D y hy).2 hr,
    mul_nonneg hr (objective_bound D x hx).1]

end
end Atlas.Discrepancy.Ellipsoid
