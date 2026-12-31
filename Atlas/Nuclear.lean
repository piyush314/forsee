import Atlas.Moments
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A Nuclear-Norm Lower Bound for Dithered Scalar Quantization of Matrix Products

All factors are finite real matrices. A thin SVD is input data, with the decomposition
and the two orthonormality conditions checked as hypotheses. We derive the product
inequality from these identities. No bound on the nuclear norm is a premise.
The stochastic interface uses two iterated expectations and diagonal second moments
from Atlas.Moments. The construction of lattice dithers is outside this module.
-/

noncomputable section
namespace Atlas.Nuclear
open Matrix Finset
open scoped Matrix BigOperators

variable {I J K D : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype D]

/-- Squared Frobenius norm, with the rows as the outer summation index. -/
def energy (X : Matrix I K ℝ) : ℝ := ∑ i, ∑ k, X i k ^ 2

theorem energy_nonneg (X : Matrix I K ℝ) : 0 ≤ energy X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem energy_transpose (X : Matrix I K ℝ) : energy Xᵀ = energy X := by
  simp only [energy, transpose_apply]
  exact sum_comm

theorem energy_trace (X : Matrix I K ℝ) : energy X = trace (X * Xᵀ) := by
  simp only [energy, trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]

theorem energy_trace' (X : Matrix I K ℝ) : energy X = trace (Xᵀ * X) := by
  rw [energy_trace, trace_mul_comm]

/-- The trace Cauchy–Schwarz inequality in squared form, by flattening the index pair. -/
theorem trace_sq_le_energy (X : Matrix I K ℝ) (Y : Matrix K I ℝ) :
    trace (X * Y) ^ 2 ≤ energy X * energy Y := by
  rw [← energy_transpose Y]
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (I × K))
    (fun p => X p.1 p.2) (fun p => Y p.2 p.1)
  simpa only [Fintype.sum_prod_type, energy, trace, diag_apply,
    transpose_apply, Matrix.mul_apply] using h

/-- A tall isometry gives a contractive projection. The slack equals a residual energy. -/
theorem project_energy [DecidableEq D] (U : Matrix I D ℝ) (hU : Uᵀ * U = 1)
    (X : Matrix I K ℝ) : energy (Uᵀ * X) ≤ energy X := by
  let Z := Uᵀ * X
  have h1 : (U * Z)ᵀ * X = Zᵀ * Z := by
    rw [transpose_mul, Matrix.mul_assoc]
  have h2 : Xᵀ * (U * Z) = Zᵀ * Z := by
    rw [← Matrix.mul_assoc]
    simp only [Z, transpose_mul, transpose_transpose]
  have h3 : (U * Z)ᵀ * (U * Z) = Zᵀ * Z := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
  have h := energy_nonneg (X - U * Z)
  rw [energy_trace', transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    h1, h2, h3, sub_self, sub_zero, trace_sub] at h
  rw [energy_trace', energy_trace' X]
  exact sub_nonneg.mp h

theorem project_energy_right [DecidableEq D] (V : Matrix J D ℝ) (hV : Vᵀ * V = 1)
    (Y : Matrix K J ℝ) : energy (Y * V) ≤ energy Y := by
  rw [← energy_transpose (Y * V), transpose_mul, ← energy_transpose Y]
  exact project_energy V hV Yᵀ

/-- Thin SVD data, allowing the empty singular-value index for a zero product. -/
structure ThinSVD (C : Matrix I J ℝ) (R : Type*) [Fintype R] [DecidableEq R] where
  U : Matrix I R ℝ
  V : Matrix J R ℝ
  σ : R → ℝ
  nonnegative : ∀ d, 0 ≤ σ d
  orthU : Uᵀ * U = 1
  orthV : Vᵀ * V = 1
  factor : C = U * diagonal σ * Vᵀ

variable [DecidableEq D]

/-- Equation (10), lower direction. The width of the input factorization is arbitrary. -/
theorem svd_energy_bound {C : Matrix I J ℝ} (sv : ThinSVD C D)
    (X : Matrix I K ℝ) (Y : Matrix K J ℝ) (hXY : X * Y = C) :
    (∑ d, sv.σ d) ^ 2 ≤ energy X * energy Y := by
  have h : (sv.Uᵀ * X) * (Y * sv.V) = diagonal sv.σ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X Y, hXY.trans sv.factor,
      Matrix.mul_assoc _ sv.Vᵀ, sv.orthV, Matrix.mul_one, ← Matrix.mul_assoc,
      sv.orthU, Matrix.one_mul]
  calc
    _ = trace ((sv.Uᵀ * X) * (Y * sv.V)) ^ 2 := by rw [h, trace_diagonal]
    _ ≤ energy (sv.Uᵀ * X) * energy (Y * sv.V) := trace_sq_le_energy _ _
    _ ≤ _ := mul_le_mul (project_energy _ sv.orthU _) (project_energy_right _ sv.orthV _)
      (energy_nonneg _) (energy_nonneg _)

/-- Equation (3) preserves the product after undoing the outer rotations.
The supplied matrix S is an inverse of T on the needed side. -/
theorem gauge_product [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    (L : Matrix I I ℝ) (T S : Matrix K K ℝ) (R : Matrix J J ℝ)
    (hL : Lᵀ * L = 1) (hT : T * S = 1) (hR : R * Rᵀ = 1) :
    (Lᵀ * (L * A * T)) * ((S * B * R) * Rᵀ) = A * B := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Lᵀ L, hL, Matrix.one_mul, hR, Matrix.mul_one,
    ← Matrix.mul_assoc T S, hT, Matrix.one_mul]

/-- The trace lower bound transfers across a gauge by projection contraction. -/
theorem gauge_energy_bound [DecidableEq I] [DecidableEq J]
    {C : Matrix I J ℝ} (sv : ThinSVD C D)
    (X : Matrix I K ℝ) (Y : Matrix K J ℝ)
    (L : Matrix I I ℝ) (R : Matrix J J ℝ)
    (hL : Lᵀ * L = 1) (hR : R * Rᵀ = 1)
    (hXY : (Lᵀ * X) * (Y * Rᵀ) = C) :
    (∑ d, sv.σ d) ^ 2 ≤ energy X * energy Y := by
  have hv : Rᵀᵀ * Rᵀ = 1 := by rw [transpose_transpose, hR]
  exact (svd_energy_bound sv _ _ hXY).trans
    (mul_le_mul (project_energy L hL _) (project_energy_right Rᵀ hv _)
      (energy_nonneg _) (energy_nonneg _))

/-- Equation (4). The bit width is meaningful for b ≥ 2. -/
def noiseConstant (b : ℕ) : ℝ := 1 / (12 * ((2 : ℝ) ^ (b - 1) - 1) ^ 2)

variable [Nonempty K]

/-- Squared row range. Taking a maximum of squares avoids any sign convention. -/
def peak (x : K → ℝ) : ℝ := univ.sup' univ_nonempty (fun k => x k ^ 2)

def ranges (X : Matrix I K ℝ) : ℝ := ∑ i, peak (X i)

theorem entry_le_peak (x : K → ℝ) (k : K) : x k ^ 2 ≤ peak x :=
  Finset.le_sup' (fun j => x j ^ 2) (mem_univ k)

theorem peak_nonneg (x : K → ℝ) : 0 ≤ peak x := by
  obtain ⟨k⟩ := ‹Nonempty K›
  exact (sq_nonneg _).trans (entry_le_peak x k)

theorem ranges_nonneg (X : Matrix I K ℝ) : 0 ≤ ranges X :=
  sum_nonneg fun _ _ => peak_nonneg _

/-- Equation (9), summed by rows. -/
theorem energy_le_ranges (X : Matrix I K ℝ) :
    energy X ≤ (Fintype.card K : ℝ) * ranges X := by
  unfold ranges energy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ ≤ ∑ _k : K, peak (X i) := Finset.sum_le_sum fun k _ => entry_le_peak _ k
    _ = _ := by simp

theorem ranges_le_energy (X : Matrix I K ℝ) : ranges X ≤ energy X := by
  refine Finset.sum_le_sum fun i _ => ?_
  apply Finset.sup'_le
  intro k hk
  exact Finset.single_le_sum (f := fun j => X i j ^ 2) (fun _ _ => sq_nonneg _) hk

/-- The two terms of (6). We keep cA and cB separate. -/
def leading (X : Matrix I K ℝ) (Y : Matrix K J ℝ) (a b : ℝ) : ℝ :=
  a * energy Y * ranges X + b * energy X * ranges Yᵀ

def bilinear (X : Matrix I K ℝ) (Y : Matrix K J ℝ) (a b : ℝ) : ℝ :=
  (Fintype.card K : ℝ) * a * b * ranges X * ranges Yᵀ

/-- Lemma 3.2. Specialization of the independent-entry variance sum to (5).
The input sum is the algebraic interface to the general product-error identity. -/
theorem variance_sum (X : Matrix I K ℝ) (Y : Matrix K J ℝ) (a b : ℝ) :
    (∑ i, ∑ j, ∑ k, (a * peak (X i) * Y k j ^ 2 +
      b * peak (Yᵀ j) * X i k ^ 2 + a * peak (X i) * (b * peak (Yᵀ j)))) =
      leading X Y a b + bilinear X Y a b := by
  simp only [Finset.sum_add_distrib]
  unfold leading bilinear
  rw [← energy_transpose Y]
  unfold energy ranges
  simp only [transpose_apply]
  congr 1
  · congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [← Finset.mul_sum]
      ring
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [← Finset.mul_sum]
      ring
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- Equations (7)–(8). Stating positivity explicitly avoids cancellation at a zero product. -/
def alpha (X : Matrix I K ℝ) : ℝ := Fintype.card K * ranges X / energy X

theorem alpha_bounds (X : Matrix I K ℝ) (hx : 0 < energy X) :
    1 ≤ alpha X ∧ alpha X ≤ Fintype.card K := by
  unfold alpha
  constructor
  · rw [le_div_iff₀ hx, one_mul]
    exact energy_le_ranges X
  · rw [div_le_iff₀ hx]
    exact mul_le_mul_of_nonneg_left (ranges_le_energy X) (by positivity)

theorem two_loss (X : Matrix I K ℝ) (Y : Matrix K J ℝ) {a b s : ℝ}
    (hx : 0 < energy X) (hy : 0 < energy Y) (hc : 0 < a + b) (hs : 0 < s) :
    leading X Y a b / ((a + b) * s ^ 2 / Fintype.card K) =
      (energy X * energy Y / s ^ 2) * ((a * alpha X + b * alpha Yᵀ) / (a + b)) := by
  unfold leading alpha
  rw [energy_transpose]
  have hk : (0 : ℝ) < Fintype.card K := by positivity
  field_simp
  ring

/-- Equation (13) and the bilinear estimate used in (14), before instantiating the SVD. -/
theorem range_floor (X : Matrix I K ℝ) (Y : Matrix K J ℝ) {a b s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : s ^ 2 ≤ energy X * energy Y) :
    (a + b) / Fintype.card K * s ^ 2 ≤ leading X Y a b ∧
      a * b / Fintype.card K * s ^ 2 ≤ bilinear X Y a b := by
  let k : ℝ := Fintype.card K
  have hk : 0 < k := by unfold k; positivity
  have hx : energy X ≤ k * ranges X := energy_le_ranges X
  have hy : energy Y ≤ k * ranges Yᵀ := by
    simpa only [energy_transpose] using energy_le_ranges Yᵀ
  have ha' := mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_right hx (energy_nonneg Y))) ha
  have hb' := mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left hy (energy_nonneg X))) hb
  have hab := mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul hx hy (energy_nonneg Y)
      (mul_nonneg hk.le (ranges_nonneg X)))) (mul_nonneg ha hb)
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hk]
    unfold leading
    change (a + b) * s ^ 2 ≤ _ * k
    linarith only [ha', hb']
  · rw [div_mul_eq_mul_div, div_le_iff₀ hk]
    change a * b * s ^ 2 ≤ k * a * b * ranges X * ranges Yᵀ * k
    linarith only [hab]

/-- Theorem 4.1 and Corollary 4.2 for every supplied thin SVD of AB.
The actual AbsMax ranges are computed from the transformed factors.
No rank or positive-output assumption is required. -/
theorem nuclear_floors [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (A : Matrix I K ℝ) (B : Matrix K J ℝ) (sv : ThinSVD (A * B) D)
    (L : Matrix I I ℝ) (T S : Matrix K K ℝ) (R : Matrix J J ℝ)
    (hL : Lᵀ * L = 1) (hT : T * S = 1) (hR : R * Rᵀ = 1) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let X := L * A * T
    let Y := S * B * R
    (a + b) / Fintype.card K * (∑ d, sv.σ d) ^ 2 ≤ leading X Y a b ∧
      (a + b + a * b) / Fintype.card K * (∑ d, sv.σ d) ^ 2 ≤
        leading X Y a b + bilinear X Y a b := by
  dsimp only
  have hg := gauge_energy_bound sv _ _ L R hL hR (gauge_product A B L T S R hL hT hR)
  obtain ⟨hlead, hbil⟩ := range_floor _ _ ha hb hg
  exact ⟨hlead, by rw [add_div, add_mul]; exact add_le_add hlead hbil⟩

/-- Equation (26). Every vector, including a zero row, can be used in this form. -/
theorem aggregate_flat (X : Matrix I K ℝ) (f : ℝ)
    (h : ∀ i, peak (X i) ≤ f * (∑ k, X i k ^ 2)) : ranges X ≤ f * energy X := by
  unfold ranges energy
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h i

/-- The finite bound underlying (17), Remark 6.2 and (21).
Here f is L/K. The bilinear term involves f² instead of f. -/
theorem flat_bounds (X : Matrix I K ℝ) (Y : Matrix K J ℝ) {a b f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ i, peak (X i) ≤ f * (∑ k, X i k ^ 2))
    (hy : ∀ j, peak (Yᵀ j) ≤ f * (∑ k, Yᵀ j k ^ 2)) :
    leading X Y a b ≤ f * (a + b) * (energy X * energy Y) ∧
      bilinear X Y a b ≤ Fintype.card K * f ^ 2 * a * b * (energy X * energy Y) := by
  have hA := aggregate_flat X f hx
  have hB := aggregate_flat Yᵀ f hy
  rw [energy_transpose] at hB
  constructor
  · calc
      _ ≤ a * energy Y * (f * energy X) + b * energy X * (f * energy Y) :=
        add_le_add (mul_le_mul_of_nonneg_left hA (mul_nonneg ha (energy_nonneg _)))
          (mul_le_mul_of_nonneg_left hB (mul_nonneg hb (energy_nonneg _)))
      _ = _ := by ring
  · unfold bilinear
    rw [mul_assoc _ (ranges X)]
    calc
      _ ≤ (Fintype.card K : ℝ) * a * b * (f * energy X * (f * energy Y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hA hB (ranges_nonneg _)
          ((ranges_nonneg X).trans hA)) (by positivity)
      _ = _ := by ring


/-- Equation (12) as an epsilon sandwich. It holds even when the remainder is
unbounded as a function of the gauge. Only a single approximate optimizer is used. -/
theorem high_rate {G : Type*} [Nonempty G] (L R : G → ℝ)
    (hL : ∀ g, 0 ≤ L g) (hR : ∀ g, 0 ≤ R g) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ η : ℝ, 0 < η → η < δ →
      let q := (⨅ g, η * L g + η ^ 2 * R g) / η
      (⨅ g, L g) ≤ q ∧ q < (⨅ g, L g) + ε := by
  have hbd : BddBelow (Set.range L) := ⟨0, by rintro _ ⟨g, rfl⟩; exact hL g⟩
  obtain ⟨g, hg⟩ := exists_lt_of_ciInf_lt
    (show (⨅ g, L g) < (⨅ g, L g) + ε / 2 from lt_add_of_pos_right _ (by positivity))
  have hrg := hR g
  refine ⟨ε / 2 / (R g + 1), by positivity, fun η hη hδη => ?_⟩
  dsimp only
  have hbd' : BddBelow (Set.range (fun i => η * L i + η ^ 2 * R i)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact add_nonneg (mul_nonneg hη.le (hL i)) (mul_nonneg (sq_nonneg _) (hR i))
  constructor
  · rw [le_div_iff₀ hη, mul_comm]
    refine le_ciInf fun i => ?_
    exact (mul_le_mul_of_nonneg_left (ciInf_le hbd i) hη.le).trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hR i)))
  · rw [div_lt_iff₀ hη, mul_comm]
    apply lt_of_le_of_lt (ciInf_le hbd' g)
    have hηR := (lt_div_iff₀ (by positivity : 0 < R g + 1)).mp hδη
    have hh : L g + η * R g < (⨅ i, L i) + ε := by linarith
    linarith only [mul_lt_mul_of_pos_left hh hη]

/-- The infimum argument in Lemma 5.1. Approximate upper bounds may be
strictly above the lower bound for every feasible gauge. -/
theorem limiting_infimum {G : Type*} (cost : G → ℝ) (v : ℝ)
    (low : ∀ g, v ≤ cost g)
    (approx : ∀ ε > (0 : ℝ), ∃ g, cost g ≤ v + ε) :
    (⨅ g, cost g) = v := by
  obtain ⟨g, _⟩ := approx 1 one_pos
  haveI : Nonempty G := ⟨g⟩
  have hbd : BddBelow (Set.range cost) := ⟨v, by rintro _ ⟨i, rfl⟩; exact low i⟩
  refine le_antisymm ?_ (le_ciInf low)
  by_contra! h
  obtain ⟨i, hi⟩ := approx (((⨅ i, cost i) - v) / 2) (by linarith)
  linarith [ciInf_le hbd i]


section Signs
/-! ## Theorem 7.1

Use the exponential upper envelope of (24). The one-step comparison is an
inequality because each remaining cosh factor is replaced by exp(x² / 2).
This gives a deterministic sign rule by comparing two finite sums.
-/

variable {P : Type*} [Fintype P]

def expPair (z v : ℝ) : ℝ := (Real.exp z + Real.exp (-z)) * Real.exp v

theorem expPair_nonneg (z v : ℝ) : 0 ≤ expPair z v := by
  unfold expPair
  positivity

theorem expPair_step (z x v : ℝ) :
    expPair (z + x) v + expPair (z - x) v ≤ 2 * expPair z (x ^ 2 / 2 + v) := by
  calc
    _ = 2 * Real.cosh x * expPair z v := by
      unfold expPair
      rw [Real.cosh_eq]
      simp only [sub_eq_add_neg, neg_add, neg_neg, Real.exp_add]
      ring
    _ ≤ 2 * Real.exp (x ^ 2 / 2) * expPair z v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.cosh_le_exp_half_sq x) (by norm_num)) (expPair_nonneg _ _)
    _ = _ := by unfold expPair; rw [Real.exp_add]; ring

/-- A is the matrix of coefficients after multiplication by λ, with p = (vector, output). -/
def potential (A : P → K → ℝ) (s : Finset K) (z : P → ℝ) (t : ℝ) :=
  ∑ p, expPair (z p) ((∑ i ∈ s, A p i ^ 2 / 2) - t)

omit [Fintype K] [Nonempty K] in
theorem potential_step [DecidableEq K] (A : P → K → ℝ) (s : Finset K)
    (i : K) (hi : i ∉ s) (z : P → ℝ) (t : ℝ) :
    potential A s (fun p => z p + A p i) t + potential A s (fun p => z p - A p i) t ≤
      2 * potential A (insert i s) z t := by
  unfold potential
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.sum_insert hi, add_sub_assoc]
  exact expPair_step _ _ _

omit [Fintype K] [Nonempty K] in
/-- Induction on the unfixed coordinates, choosing one of the two signs at each step. -/
theorem sign_selection (A : P → K → ℝ) (s : Finset K) (z : P → ℝ) (t : ℝ) :
    ∃ u : K → ℝ, (∀ i, u i = 1 ∨ u i = -1) ∧
      (∑ p, expPair (z p + ∑ i ∈ s, A p i * u i) (-t)) ≤ potential A s z t := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp [potential]⟩
  | @insert i s hi ih =>
    have hs := potential_step A s i hi z t
    have choice : ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
        potential A s (fun p => z p + A p i * c) t ≤ potential A (insert i s) z t := by
      by_cases hp : potential A s (fun p => z p + A p i) t ≤ potential A (insert i s) z t
      · exact ⟨1, Or.inl rfl, by simpa only [mul_one] using hp⟩
      · refine ⟨-1, Or.inr rfl, ?_⟩
        simp only [mul_neg_one, ← sub_eq_add_neg]
        linarith only [hp, hs]
    obtain ⟨c, hc, hpot⟩ := choice
    obtain ⟨u, hu, hsum⟩ := ih (fun p => z p + A p i * c)
    refine ⟨Function.update u i c, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact hc
      · simpa [hj] using hu j
    · refine le_trans ?_ (hsum.trans hpot)
      apply le_of_eq
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_insert hi, Function.update_self, ← add_assoc]
      have hsame : (∑ j ∈ s, A p j * Function.update u i c j) =
          ∑ j ∈ s, A p j * u j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
      rw [hsame]

theorem expPair_cert {z t : ℝ} (h : expPair z (-t) < 1) : |z| < t := by
  have h1 : Real.exp z * Real.exp (-t) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Real.exp_pos (-z)).le) (Real.exp_pos _).le) h
  have h2 : Real.exp (-z) * Real.exp (-t) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (Real.exp_pos z).le) (Real.exp_pos _).le) h
  rw [← Real.exp_add, Real.exp_lt_one_iff] at h1 h2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

omit [Nonempty K] in
theorem certified_signs (A : P → K → ℝ) (t : ℝ)
    (h : potential A univ (fun _ => 0) t < 1) :
    ∃ u : K → ℝ, (∀ i, u i = 1 ∨ u i = -1) ∧ ∀ p, |∑ i, A p i * u i| < t := by
  obtain ⟨u, hu, hsum⟩ := sign_selection A univ (fun _ => 0) t
  refine ⟨u, hu, fun p => ?_⟩
  simp only [zero_add] at hsum
  apply expPair_cert
  exact lt_of_le_of_lt
    (Finset.single_le_sum (f := fun q => expPair (∑ i, A q i * u i) (-t))
      (fun _ _ => expPair_nonneg _ _) (mem_univ p)) (hsum.trans_lt h)

end Signs

/-- The normalized threshold for N input vectors in dimension d. -/
def threshold (N d : ℕ) : ℝ :=
  Real.sqrt (2 * Real.log (4 * (N : ℝ) * d) / d)

omit [Nonempty K] in
/-- Initial potential estimate. Here q bounds each row's squared coefficient sum. -/
theorem initial_estimate {P : Type*} [Fintype P] (A : P → K → ℝ) (q t : ℝ)
    (h : ∀ p, (∑ i, A p i ^ 2) ≤ q) :
    potential A univ (fun _ => 0) t ≤
      (Fintype.card P : ℝ) * (2 * Real.exp (q / 2 - t)) := by
  calc
    _ ≤ ∑ _ : P, 2 * Real.exp (q / 2 - t) := by
      refine Finset.sum_le_sum fun p _ => ?_
      simp only [expPair, neg_zero, Real.exp_zero, one_add_one_eq_two]
      rw [show (∑ i, A p i ^ 2 / 2) = (∑ i, A p i ^ 2) / 2 by
        simp only [div_eq_mul_inv, Finset.sum_mul]]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (sub_le_sub_right (div_le_div_of_nonneg_right (h p)
          (by norm_num)) _)) (by norm_num)
    _ = _ := by simp

/-- Theorem 7.1, squared Hadamard entries and unit-ball inputs.
This proof does not need the rows of H to be orthogonal. -/
theorem flatten_unit [Nonempty J] (H : Matrix K K ℝ) (x : J → K → ℝ)
    (hH : ∀ k i, H k i ^ 2 = 1 / (Fintype.card K : ℝ))
    (hx : ∀ j, (∑ i, x j i ^ 2) ≤ 1) :
    ∃ u : K → ℝ, (∀ i, u i = 1 ∨ u i = -1) ∧
      ∀ j k, |∑ i, H k i * x j i * u i| < threshold (Fintype.card J) (Fintype.card K) := by
  let d : ℝ := Fintype.card K
  let n : ℝ := Fintype.card J
  have hd : 1 ≤ d := by
    unfold d
    exact_mod_cast Fintype.card_pos (α := K)
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast Fintype.card_pos (α := J)
  have hd0 : 0 < d := by linarith
  have hn0 : 0 < n := by linarith
  have h4 : 1 < 4 * n * d := by nlinarith [mul_le_mul hn hd (by norm_num) hn0.le]
  let τ := threshold (Fintype.card J) (Fintype.card K)
  have hlog := Real.log_pos h4
  have hτ : 0 < τ := Real.sqrt_pos.2 (show 0 < 2 * Real.log (4 * n * d) / d by positivity)
  have hτ2 : τ ^ 2 = 2 * Real.log (4 * n * d) / d :=
    Real.sq_sqrt (show 0 ≤ 2 * Real.log (4 * n * d) / d by positivity)
  let w := d * τ
  have hw : 0 < w := mul_pos hd0 hτ
  let A : J × K → K → ℝ := fun p i => w * (H p.2 i * x p.1 i)
  have hA : ∀ p, (∑ i, A p i ^ 2) ≤ w ^ 2 / d := by
    intro p
    simp only [A, mul_pow, hH, ← Finset.mul_sum]
    change w ^ 2 * (1 / d * (∑ i, x p.1 i ^ 2)) ≤ _
    calc
      _ ≤ w ^ 2 * (1 / d * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hx _) (by positivity))
          (sq_nonneg _)
      _ = _ := by ring
  have hexp : w ^ 2 / d / 2 - w * τ = -Real.log (4 * n * d) := by
    unfold w
    field_simp at hτ2 ⊢
    nlinarith
  have hpot : potential A univ (fun _ => 0) (w * τ) < 1 := by
    apply lt_of_le_of_lt (initial_estimate A _ _ hA)
    rw [hexp, Real.exp_neg, Real.exp_log (by positivity), Fintype.card_prod, Nat.cast_mul]
    change n * d * (2 * (4 * n * d)⁻¹) < 1
    rw [← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hn0 hd0]
  obtain ⟨u, hu, hu'⟩ := certified_signs A _ hpot
  refine ⟨u, hu, fun j k => ?_⟩
  have he := hu' (j,k)
  simp only [A, mul_assoc, ← Finset.mul_sum, abs_mul, abs_of_pos hw] at he
  simp only [mul_assoc]
  exact lt_of_mul_lt_mul_left he hw.le


/-! ## Exact energy minimizers and full-rank gauge construction -/

omit [Nonempty K] in
/-- Energy is preserved by multiplication on the left by a column isometry. -/
theorem isometry_energy (U : Matrix I D ℝ) (hU : Uᵀ * U = 1) (X : Matrix D K ℝ) :
    energy (U * X) = energy X := by
  rw [energy_trace', transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U,
      hU, Matrix.one_mul, ← energy_trace']

def roots (σ : D → ℝ) : Matrix D D ℝ := diagonal (fun i => Real.sqrt (σ i))

theorem roots_sq (σ : D → ℝ) (hs : ∀ d, 0 ≤ σ d) :
    roots σ * roots σ = diagonal σ := by
  unfold roots
  rw [diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (hs i))

omit [Nonempty K] in
theorem roots_gram (σ : D → ℝ) (hs : ∀ d, 0 ≤ σ d)
    (H : Matrix D K ℝ) (hH : H * Hᵀ = 1) :
    (roots σ * H) * (roots σ * H)ᵀ = diagonal σ := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc H Hᵀ, hH, Matrix.one_mul,
    show (roots σ)ᵀ = roots σ from diagonal_transpose _, roots_sq σ hs]

omit [Nonempty K] in
/-- Equation (10), upper direction. H may consist of r rows of a K×K orthogonal
matrix, including the first r rows of the identity for ordinary zero padding. -/
theorem optimal_factors {C : Matrix I J ℝ} (sv : ThinSVD C D)
    (H : Matrix D K ℝ) (hH : H * Hᵀ = 1) :
    let Z := roots sv.σ * H
    let X := sv.U * Z
    let Y := (sv.V * Z)ᵀ
    X * Y = C ∧ energy X = ∑ d, sv.σ d ∧ energy Y = ∑ d, sv.σ d := by
  dsimp only
  have hz := roots_gram sv.σ sv.nonnegative H hH
  have he : energy (roots sv.σ * H) = ∑ d, sv.σ d := by
    rw [energy_trace, hz, trace_diagonal]
  refine ⟨?_, (isometry_energy _ sv.orthU _).trans he, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ sv.Vᵀ, hz,
      ← Matrix.mul_assoc]
    exact sv.factor.symm
  · rw [energy_transpose, isometry_energy _ sv.orthV, he]

omit [Nonempty K] in
/-- Lemma 5.1, full-rank case. A direct SVD construction avoids square roots of
Gram matrices. N is UᵀA and its inverse is BVΣ⁻¹. -/
theorem balance_full [DecidableEq K] (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    (sv : ThinSVD (A * B) K) (hs : ∀ k, 0 < sv.σ k) :
    ∃ T S : Matrix K K ℝ, T * S = 1 ∧
      A * T = sv.U * roots sv.σ ∧ S * B = roots sv.σ * sv.Vᵀ := by
  let W : Matrix K K ℝ := diagonal fun i => (Real.sqrt (sv.σ i))⁻¹
  have hw : roots sv.σ * W = 1 := by
    unfold roots W
    rw [diagonal_mul_diagonal]
    have hf : (fun i => Real.sqrt (sv.σ i) * (Real.sqrt (sv.σ i))⁻¹) =
        (fun _ : K => (1 : ℝ)) := funext fun i => mul_inv_cancel₀ (Real.sqrt_pos.mpr (hs i)).ne'
    rw [hf, diagonal_one]
  have wh := Matrix.mul_eq_one_comm.mp hw
  have fac : A * B = sv.U * (roots sv.σ * roots sv.σ) * sv.Vᵀ := by
    rw [roots_sq _ sv.nonnegative]
    exact sv.factor
  let T := B * sv.V * W
  let S := W * sv.Uᵀ * A
  have hT : A * T = sv.U * roots sv.σ := by
    unfold T
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      congrArg (fun M : Matrix I J ℝ => M * sv.V) fac, Matrix.mul_assoc _ sv.Vᵀ,
      sv.orthV, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_assoc _ (roots sv.σ), hw,
      Matrix.mul_one]
  have hS : S * B = roots sv.σ * sv.Vᵀ := by
    unfold S
    rw [Matrix.mul_assoc, congrArg (fun M : Matrix I J ℝ => W * sv.Uᵀ * M) fac,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc W,
      sv.orthU, Matrix.mul_one, ← Matrix.mul_assoc W, wh, Matrix.one_mul]
  refine ⟨T, S, Matrix.mul_eq_one_comm.mp ?_, hT, hS⟩
  change W * sv.Uᵀ * A * T = 1
  rw [Matrix.mul_assoc, hT, ← Matrix.mul_assoc, Matrix.mul_assoc W, sv.orthU,
    Matrix.mul_one, wh]

omit [Nonempty K] in
/-- The full-rank minimum is attained by a finite change of basis. -/
theorem balance_minimum [DecidableEq K] (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    (sv : ThinSVD (A * B) K) (hs : ∀ k, 0 < sv.σ k) :
    ∃ T S : Matrix K K ℝ, T * S = 1 ∧
      energy (A * T) * energy (S * B) = (∑ k, sv.σ k) ^ 2 := by
  obtain ⟨T, S, hTS, ht, hs'⟩ := balance_full A B sv hs
  have hr : (roots sv.σ)ᵀ = roots sv.σ := diagonal_transpose _
  have he : energy (roots sv.σ) = ∑ i, sv.σ i := by
    rw [energy_trace, hr, roots_sq _ sv.nonnegative, trace_diagonal]
  refine ⟨T, S, hTS, ?_⟩
  rw [ht, hs', isometry_energy _ sv.orthU, ← energy_transpose (roots sv.σ * sv.Vᵀ),
    transpose_mul, transpose_transpose, hr, isometry_energy _ sv.orthV, he, sq]

/-- A flattened square-root singular block, including rectangular H for r < K. -/
theorem spread_roots (σ : D → ℝ) (hs : ∀ d, 0 ≤ σ d) (H : Matrix D K ℝ)
    (hH : H * Hᵀ = 1) {f : ℝ} (hmax : ∀ d k, H d k ^ 2 ≤ f) :
    ∀ d, peak ((roots σ * H) d) ≤ f * (∑ k, (roots σ * H) d k ^ 2) := by
  intro d
  have hrow : (∑ k, (roots σ * H) d k ^ 2) = σ d := by
    have h := congrArg (fun M : Matrix D D ℝ => M d d) (roots_gram σ hs H hH)
    simpa only [Matrix.mul_apply, transpose_apply, diagonal_apply_eq, sq] using h
  rw [hrow]
  apply Finset.sup'_le
  intro k _
  simp only [roots, diagonal_mul, mul_pow, Real.sq_sqrt (hs d)]
  rw [mul_comm f]
  exact mul_le_mul_of_nonneg_left (hmax d k) (hs d)

/-- Theorem 6.1 and Remark 6.2 evaluated on the aligned rank-r singular block.
Outer zero rows and columns can be omitted since they have zero range and energy. -/
theorem aligned_bounds (σ : D → ℝ) (hs : ∀ d, 0 ≤ σ d) (H : Matrix D K ℝ)
    (hH : H * Hᵀ = 1) {f a b : ℝ} (hmax : ∀ d k, H d k ^ 2 ≤ f)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let Z := roots σ * H
    leading Z Zᵀ a b ≤ f * (a + b) * (∑ d, σ d) ^ 2 ∧
      bilinear Z Zᵀ a b ≤ Fintype.card K * f ^ 2 * a * b * (∑ d, σ d) ^ 2 := by
  dsimp only
  have he : energy (roots σ * H) = ∑ d, σ d := by
    rw [energy_trace, roots_gram σ hs H hH, trace_diagonal]
  have hf := spread_roots σ hs H hH hmax
  have h := flat_bounds (roots σ * H) (roots σ * H)ᵀ ha hb hf (by rwa [transpose_transpose])
  simpa only [energy_transpose, he, sq] using h


/-- Theorem 7.1 for vectors of arbitrary norm. The same signs serve all vectors.
The proof checks the estimate and the sign construction, not a runtime model. -/
theorem flatten [Nonempty J] (H : Matrix K K ℝ) (x : J → K → ℝ)
    (hH : ∀ k i, H k i ^ 2 = 1 / (Fintype.card K : ℝ)) :
    ∃ u : K → ℝ, (∀ i, u i = 1 ∨ u i = -1) ∧ ∀ j k,
      |∑ i, H k i * x j i * u i| ≤ Real.sqrt (∑ i, x j i ^ 2) *
        threshold (Fintype.card J) (Fintype.card K) := by
  let r : J → ℝ := fun j => Real.sqrt (∑ i, x j i ^ 2)
  let y : J → K → ℝ := fun j i => x j i / r j
  have hr : ∀ j, r j ^ 2 = ∑ i, x j i ^ 2 := fun j =>
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hy : ∀ j, (∑ i, y j i ^ 2) ≤ 1 := by
    intro j
    simp only [y, div_pow]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← hr j]
    by_cases hz : r j = 0
    · simp [hz]
    · rw [mul_inv_cancel₀ (pow_ne_zero _ hz)]
  have hx : ∀ j i, x j i = r j * y j i := by
    intro j i
    unfold y
    by_cases hz : r j = 0
    · rw [hz, zero_mul]
      have hle : x j i ^ 2 ≤ ∑ k, x j k ^ 2 :=
        Finset.single_le_sum (f := fun k => x j k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      rw [← hr, hz] at hle
      nlinarith
    · field_simp
  obtain ⟨u, hu, h⟩ := flatten_unit H y hH hy
  refine ⟨u, hu, fun j k => ?_⟩
  have hpos : 0 ≤ r j := Real.sqrt_nonneg _
  have he : (∑ i, H k i * x j i * u i) = r j * ∑ i, H k i * y j i * u i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx j i]
    ring
  rw [he, abs_mul, abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_left (h j k).le hpos

omit [Nonempty K] in
/-- The worst-vector obstruction of §8.2.
For each column of an orthogonal matrix there is a unit input with a unit peak. -/
theorem spike [DecidableEq K] (W : Matrix K K ℝ) (h : Wᵀ * W = 1) (k : K) :
    ∃ x : K → ℝ, (∑ i, x i ^ 2) = 1 ∧
      (∑ i, W i k * x i) ^ 2 = 1 := by
  have hh := congrArg (fun M : Matrix K K ℝ => M k k) h
  have hc : (∑ i, W i k * W i k) = 1 := by
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq] using hh
  exact ⟨fun i => W i k, by simpa only [sq] using hc, by rw [hc, one_pow]⟩


/-- After extending the thin singular vectors to orthogonal bases, the outer
maps are coordinate embeddings. Each output row is either zero or a selected row. -/
structure Padding (U : Matrix I D ℝ) : Prop where
  orth : Uᵀ * U = 1
  row : ∀ i, (∀ d, U i d = 0) ∨ ∃ d, ∀ e, U i e = if e = d then 1 else 0

theorem pad_flat {U : Matrix I D ℝ} (hU : Padding U) (Z : Matrix D K ℝ)
    {f : ℝ} (hz : ∀ d, peak (Z d) ≤ f * (∑ k, Z d k ^ 2)) :
    ∀ i, peak ((U * Z) i) ≤ f * (∑ k, (U * Z) i k ^ 2) := by
  intro i
  rcases hU.row i with hi | ⟨d, hd⟩
  · have hzero : (U * Z) i = fun _ => 0 := by
      funext k
      simp [Matrix.mul_apply, hi]
    rw [hzero]
    apply Finset.sup'_le
    intro k _
    simp
  · have he : (U * Z) i = Z d := by
      funext k
      simp [Matrix.mul_apply, hd]
    rw [he]
    exact hz d

/-- Theorem 6.1, full-rank case. Given the orthogonal basis extensions as data
through their padding property, construct an actual invertible inner transform
for any specified orthogonal H. The same proof works for rectangular A and B. -/
theorem full_gauge [DecidableEq K] (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    (sv : ThinSVD (A * B) K) (hs : ∀ k, 0 < sv.σ k)
    (L : Matrix I I ℝ) (R : Matrix J J ℝ)
    (hL : Padding (L * sv.U)) (hR : Padding (Rᵀ * sv.V))
    (H : Matrix K K ℝ) (hH : H * Hᵀ = 1)
    {f a b : ℝ} (hmax : ∀ d k, H d k ^ 2 ≤ f) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ T S : Matrix K K ℝ, T * S = 1 ∧
      leading (L * A * T) (S * B * R) a b ≤ f * (a + b) * (∑ d, sv.σ d) ^ 2 ∧
      bilinear (L * A * T) (S * B * R) a b ≤
        Fintype.card K * f ^ 2 * a * b * (∑ d, sv.σ d) ^ 2 := by
  obtain ⟨T, S, hTS, ht, hs'⟩ := balance_full A B sv hs
  let Z := roots sv.σ * H
  have hz : energy Z = ∑ d, sv.σ d := by
    rw [energy_trace, roots_gram _ sv.nonnegative H hH, trace_diagonal]
  have hflat := spread_roots _ sv.nonnegative H hH hmax
  have hx : L * A * (T * H) = (L * sv.U) * Z := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A T, ht]
    simp only [Z, Matrix.mul_assoc]
  have hy : Hᵀ * S * B * R = (Rᵀ * sv.V * Z)ᵀ := by
    rw [Matrix.mul_assoc Hᵀ S, hs']
    simp only [Z, transpose_mul, transpose_transpose, roots, diagonal_transpose, Matrix.mul_assoc]
  refine ⟨T * H, Hᵀ * S, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc H Hᵀ, hH, Matrix.one_mul, hTS]
  · rw [hx, hy]
    have hp := flat_bounds ((L * sv.U) * Z) ((Rᵀ * sv.V) * Z)ᵀ ha hb
      (pad_flat hL _ hflat) (by rw [transpose_transpose]; exact pad_flat hR _ hflat)
    rw [energy_transpose, isometry_energy _ hL.orth, isometry_energy _ hR.orth, hz, ← sq] at hp
    exact hp

open Filter Topology in
/-- Equation (21) for any regularization sequence with the energy limit of
Lemma 5.1. The conclusion gives an explicit additive remainder tending to zero. -/
theorem flat_limit {α : Type*} {l : Filter α}
    (X : α → Matrix I K ℝ) (Y : α → Matrix K J ℝ) {s a b f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Tendsto (fun n => energy (X n) * energy (Y n)) l (𝓝 (s ^ 2)))
    (hx : ∀ n i, peak (X n i) ≤ f * (∑ k, X n i k ^ 2))
    (hy : ∀ n j, peak ((Y n)ᵀ j) ≤ f * (∑ k, (Y n)ᵀ j k ^ 2)) :
    ∃ rem : α → ℝ, Tendsto rem l (𝓝 0) ∧
      ∀ n, leading (X n) (Y n) a b ≤ f * (a + b) * s ^ 2 + rem n := by
  refine ⟨fun n => f * (a + b) * (energy (X n) * energy (Y n) - s ^ 2), ?_, ?_⟩
  · have ht : f * (a + b) * (s ^ 2 - s ^ 2) = (0 : ℝ) := by ring
    rw [← ht]
    exact (h.sub (tendsto_const_nhds (x := s ^ 2))).const_mul (f * (a + b))
  · intro n
    apply le_trans (flat_bounds _ _ ha hb (hx n) (hy n)).1
    exact le_of_eq (by ring)

/-- Lemma 3.2 at the moment level, using the two independent expectations and
the centered, uncorrelated entry conditions from the general product identity.
This is the squared error in the rotated output coordinates. -/
theorem dither_error {Ω Ψ : Type*} {P : Atlas.Moments.Mean Ω} {Q : Atlas.Moments.Mean Ψ}
    (X : Matrix I K ℝ) (Y : Matrix K J ℝ) (a b : ℝ)
    (Z : I → K → Ω → ℝ) (W : K → J → Ψ → ℝ)
    (hZ : ∀ i, P.Diagonal (Z i) (fun _ => a * peak (X i)))
    (hW : ∀ j, Q.Diagonal (fun k => W k j) (fun _ => b * peak (Yᵀ j))) :
    P.E (fun w => Q.E (fun t => ∑ i, ∑ j,
      ((∑ k, (X i k + Z i k w) * (Y k j + W k j t)) - ∑ k, X i k * Y k j)^2)) =
      leading X Y a b + bilinear X Y a b := by
  exact (Atlas.Moments.Mean.unclipped X Y Z W
    (fun i _ => a * peak (X i)) (fun _ j => b * peak (Yᵀ j)) hZ hW).trans
    (variance_sum X Y a b)

/-- Undoing the outer rotations preserves squared error for every realization. -/
theorem undo_energy [DecidableEq I] [DecidableEq J]
    (L : Matrix I I ℝ) (R : Matrix J J ℝ)
    (hL : Lᵀ * L = 1) (hR : R * Rᵀ = 1) (E : Matrix I J ℝ) :
    energy (Lᵀ * E * Rᵀ) = energy E := by
  have hL' : Lᵀᵀ * Lᵀ = 1 := by
    rw [transpose_transpose]
    exact Matrix.mul_eq_one_comm.mp hL
  rw [← energy_transpose, transpose_mul, transpose_transpose,
    isometry_energy R (Matrix.mul_eq_one_comm.mp hR), energy_transpose,
    isometry_energy Lᵀ hL']


omit [Nonempty K] in
/-- Appendix B. The support function of the image of the unit cube. -/
theorem cube_support (z : K → ℝ) :
    IsGreatest {t : ℝ | ∃ a : K → ℝ, (∀ k, |a k| ≤ 1) ∧ t = ∑ k, z k * a k}
      (∑ k, |z k|) := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun k => if 0 ≤ z k then 1 else -1, ?_, ?_⟩
    · intro k
      by_cases h : 0 ≤ z k <;> simp [h]
    · refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : 0 ≤ z k
      · simp [h, abs_of_nonneg h]
      · simp [h, abs_of_neg (lt_of_not_ge h)]
  · rintro _ ⟨a, ha, rfl⟩
    refine Finset.sum_le_sum fun k _ => ?_
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (ha k) (abs_nonneg _)).trans (mul_one _).le)

omit [Nonempty K] in
/-- Appendix B, necessity. A Kashin representation at scale c = λ₀ / √n
implies the support inequality for the transpose. -/
theorem frame_necessity (F : Matrix I K ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hk : ∀ x : I → ℝ, ∃ a : K → ℝ,
      (∀ i, ∑ k, F i k * a k = x i) ∧
      (∀ k, |a k| ≤ c * Real.sqrt (∑ i, x i ^ 2))) (x : I → ℝ) :
    Real.sqrt (∑ i, x i ^ 2) ≤ c * ∑ k, |∑ i, F i k * x i| := by
  let r := Real.sqrt (∑ i, x i ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  obtain ⟨a, ha, hbound⟩ := hk x
  have h : r * r ≤ r * (c * ∑ k, |∑ i, F i k * x i|) := by
    calc
      _ = ∑ i, x i ^ 2 := Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = ∑ i, x i * ∑ k, F i k * a k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ha, sq]
      _ = ∑ k, (∑ i, F i k * x i) * a k := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        apply le_trans (le_abs_self _)
        rw [abs_mul]
        exact le_trans (mul_le_mul_of_nonneg_left (hbound k) (abs_nonneg _))
          (le_of_eq (by change _ * (c * r) = _; ring))
  rcases hr.eq_or_lt with hz | hp
  · change r ≤ _
    rw [← hz]
    positivity
  · exact le_of_mul_le_mul_left h hp

omit [Nonempty K] in
/-- Equivalence (29)–(30) phrased as a bound on the coefficients.
The zero input is admitted in both directions. -/
theorem frame_unit_equiv (F : Matrix I K ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (∀ x : I → ℝ, ∃ a : K → ℝ,
      (∀ i, ∑ k, F i k * a k = x i) ∧
      (∀ k, |a k| ≤ c * Real.sqrt (∑ i, x i ^ 2))) ↔
    (∀ x : I → ℝ, (∑ i, x i ^ 2) ≤ 1 → ∃ a : K → ℝ,
      (∀ i, ∑ k, F i k * a k = x i) ∧ ∀ k, |a k| ≤ c) := by
  constructor
  · intro h x hx
    obtain ⟨a, ha, hab⟩ := h x
    have hle : Real.sqrt (∑ i, x i ^ 2) ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx
    exact ⟨a, ha, fun k => (hab k).trans
      ((mul_le_mul_of_nonneg_left hle hc).trans (mul_one c).le)⟩
  · intro h x
    let r := Real.sqrt (∑ i, x i ^ 2)
    let y := fun i => x i / r
    have hr : r ^ 2 = ∑ i, x i ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hy : (∑ i, y i ^ 2) ≤ 1 := by
      simp only [y, div_pow]
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← hr]
      by_cases hz : r = 0
      · simp [hz]
      · rw [mul_inv_cancel₀ (pow_ne_zero _ hz)]
    have hx : ∀ i, x i = r * y i := by
      intro i
      unfold y
      by_cases hz : r = 0
      · rw [hz, zero_mul]
        have hle : x i ^ 2 ≤ ∑ k, x k ^ 2 :=
          Finset.single_le_sum (f := fun k => x k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
        rw [← hr, hz] at hle
        nlinarith
      · field_simp
    obtain ⟨a, ha, hab⟩ := h y hy
    refine ⟨fun k => r * a k, ?_, ?_⟩
    · intro i
      rw [hx i, ← ha i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    · intro k
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      change |r * a k| ≤ c * r
      rw [abs_mul, abs_of_nonneg hr0, mul_comm c]
      exact mul_le_mul_of_nonneg_left (hab k) hr0

end Atlas.Nuclear
