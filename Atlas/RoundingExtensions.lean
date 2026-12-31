import Atlas.Discrepancy
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Probability.Integration
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Data.Real.StarOrdered

/-!
# Rounding with square-integrable inputs and cached residuals

The sample space can be arbitrary. Only the row and column index sets are finite.
Arithmetic charges below count operations on real scalars.
-/

noncomputable section
open Finset MeasureTheory ProbabilityTheory
namespace Atlas.Discrepancy

variable {I J P Ω : Type*} [Fintype I] [Fintype J] [Fintype P]

section Moments
variable [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → I → ℝ)

def inputMoment (i k : I) : ℝ := ∫ ω, X ω i * X ω k ∂μ

def inputMean (i : I) : ℝ := ∫ ω, X ω i ∂μ

variable (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ)
include hX

theorem dot_L2 (e : I → ℝ) : MemLp (fun ω => dot (X ω) e) 2 μ := by
  unfold dot
  apply memLp_finset_sum
  intro i _
  simpa only [mul_comm] using (hX i).const_mul (e i)

/-- Equation (13) requires no invertibility or independence. -/
theorem integral_dot_sq (e : I → ℝ) :
    (∫ ω, dot (X ω) e ^ 2 ∂μ) = quad (inputMoment μ X) e := by
  let F := fun i k ω => e i * (X ω i * X ω k) * e k
  have hF (i k : I) : Integrable (F i k) μ :=
    (((hX i).integrable_mul (hX k)).const_mul (e i)).mul_const (e k)
  have he : (fun ω => dot (X ω) e ^ 2) = (fun ω => ∑ i, ∑ k, F i k ω) := by
    funext ω
    simp only [dot, sq, Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    unfold F
    ring
  rw [he, integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun k _ => hF i k)]
  unfold quad inputMoment
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun k _ => hF i k)]
  simp only [F, integral_mul_const, integral_const_mul]

theorem integral_static (E : J → I → ℝ) :
    (∫ ω, energy (fun j => dot (X ω) (E j)) ∂μ) =
      ∑ j, quad (inputMoment μ X) (E j) := by
  unfold energy
  rw [integral_finset_sum _ (fun j _ => (dot_L2 μ X hX (E j)).integrable_sq)]
  exact sum_congr rfl fun j _ => integral_dot_sq μ X hX (E j)

/-- Theorem 4.1. The selected matrix attains all column minima and the global minimum. -/
theorem integral_static_minimum (R : J → Finset (I → ℝ)) (hr : ∀ j, (R j).Nonempty) :
    ∃ E : J → I → ℝ, (∀ j, E j ∈ R j) ∧
      (∀ j, ∀ e ∈ R j, quad (inputMoment μ X) (E j) ≤ quad (inputMoment μ X) e) ∧
      (∫ ω, energy (fun j => dot (X ω) (E j)) ∂μ) =
        (∑ j, quad (inputMoment μ X) (E j)) ∧
      ∀ F : J → I → ℝ, (∀ j, F j ∈ R j) →
        (∫ ω, energy (fun j => dot (X ω) (E j)) ∂μ) ≤
        ∫ ω, energy (fun j => dot (X ω) (F j)) ∂μ := by
  choose E hE hmin using fun j => exists_min_image (R j) (quad (inputMoment μ X)) (hr j)
  refine ⟨E,hE,hmin,integral_static μ X hX E,?_⟩
  intro F hF
  rw [integral_static μ X hX, integral_static μ X hX]
  exact sum_le_sum fun j _ => hmin j (F j) (hF j)

variable [IsProbabilityMeasure μ]

theorem integral_dot_mean (e : I → ℝ) :
    (∫ ω, dot (X ω) e ∂μ) = dot (inputMean μ X) e := by
  unfold dot inputMean
  rw [integral_finset_sum _ (fun i _ => ((hX i).integrable (by norm_num)).mul_const (e i))]
  simp only [integral_mul_const]

theorem integral_bias_loss (e : I → ℝ) (c : ℝ) :
    (∫ ω, (dot (X ω) e + c)^2 ∂μ) =
      quad (centered (inputMoment μ X) (inputMean μ X)) e + (dot (inputMean μ X) e + c)^2 := by
  have he : (fun ω => (dot (X ω) e + c)^2) =
      (fun ω => dot (X ω) e ^ 2 + (2*c)*dot (X ω) e + c^2) := by funext ω; ring
  have hd := dot_L2 μ X hX e
  have ht := (hd.integrable (by norm_num)).const_mul (2*c)
  have hsum : Integrable (fun ω => dot (X ω) e ^ 2 + (2*c)*dot (X ω) e) μ := hd.integrable_sq.add ht
  rw [he, integral_add hsum (integrable_const _),
    integral_add hd.integrable_sq ht, integral_const_mul, integral_const,
    integral_dot_mean μ X hX, integral_dot_sq μ X hX,
    mean_split (inputMoment μ X) (inputMean μ X)]
  simp only [measureReal_univ_eq_one, one_smul]
  ring

/-- Remark 4.2, including uniqueness of the optimal bias. -/
theorem integral_optimal_bias (e : I → ℝ) (c : ℝ) :
    let q := quad (centered (inputMoment μ X) (inputMean μ X)) e
    q ≤ (∫ ω, (dot (X ω) e + c)^2 ∂μ) ∧
    ((∫ ω, (dot (X ω) e + c)^2 ∂μ) = q ↔ c = -dot (inputMean μ X) e) := by
  intro q
  rw [integral_bias_loss μ X hX]
  refine ⟨le_add_of_nonneg_right (sq_nonneg _), ?_⟩
  change q + _ = q ↔ _
  rw [add_eq_left, sq_eq_zero_iff, add_comm, eq_neg_iff_add_eq_zero]

end Moments

/-- Last assertion of Lemma 2.1, averaging the offset on the entire unit interval. -/
theorem uniform_offset :
    (∫ t : ℝ in (0 : ℝ)..1, t * (1-t)) = 1/6 := by
  have he : (fun t : ℝ => t*(1-t)) = fun t => t - t^2 := by funext t; ring
  have h1 : IntervalIntegrable (fun t : ℝ => t) volume 0 1 := continuous_id.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t : ℝ => t^2) volume 0 1 := (continuous_id.pow 2).intervalIntegrable _ _
  rw [he, intervalIntegral.integral_sub h1 h2, integral_id, integral_pow]
  norm_num

section Laws
variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Only pairwise independence is needed for the reference energy. -/
theorem independent_energy (X : Ω → I → ℝ) (V : I → P → ℝ) (g : P → ℝ) (v : I → ℝ)
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ)
    (hzero : ∀ i, (∫ ω, X ω i ∂μ) = 0)
    (hdiag : ∀ i, (∫ ω, X ω i ^ 2 ∂μ) = v i)
    (hind : ∀ i k, i ≠ k → IndepFun (fun ω => X ω i) (fun ω => X ω k) μ) :
    (∫ ω, loss V g (X ω) ∂μ) = energy g + ∑ i, v i * energy (V i) := by
  classical
  let e := fun j i => V i j
  have hcol (j : P) :
      (∫ ω, (dot (X ω) (e j) + g j)^2 ∂μ) = g j ^ 2 + ∑ i, v i * (V i j)^2 := by
    have hm : inputMean μ X = 0 := funext hzero
    rw [integral_bias_loss μ X hX, hm, add_comm]
    simp only [dot, Pi.zero_apply, zero_mul, sum_const_zero, zero_add, quad, centered, sub_zero]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single i]
    · have hd : inputMoment μ X i i = v i := by simpa [inputMoment,sq] using hdiag i
      rw [hd]
      dsimp [e]
      ring
    · intro k _ hki
      have hoff := (hind i k (Ne.symm hki)).integral_mul' (hX i).1 (hX k).1
      rw [hzero, zero_mul] at hoff
      simp [inputMoment, hoff]
    · simp
  have hi (j : P) : Integrable (fun ω => (dot (X ω) (e j) + g j)^2) μ :=
    ((dot_L2 μ X hX (e j)).add (memLp_const (g j))).integrable_sq
  have he : (fun ω => loss V g (X ω)) = (fun ω => ∑ j, (dot (X ω) (e j) + g j)^2) := by
    simp only [loss, energy, dot, imageVec, e, add_comm]
  rw [he, integral_finset_sum _ (fun j _ => hi j)]
  simp only [hcol, sum_add_distrib, energy, Finset.mul_sum]
  rw [sum_comm (f := fun j i => v i * V i j ^ 2)]

/-- Equation (3) on any probability space. A binary variable of mean θ has
upper-endpoint probability θ. Binary support need only hold almost everywhere. -/
theorem integral_same_grid (d θ : I → ℝ) (B : Ω → I → ℝ) (V : I → P → ℝ) (g : P → ℝ)
    (hB : ∀ i, Measurable (fun ω => B ω i)) (hb : ∀ᵐ ω ∂μ, Binary (B ω))
    (hm : ∀ i, (∫ ω, B ω i ∂μ) = θ i)
    (hind : ∀ i k, i ≠ k → IndepFun (fun ω => B ω i) (fun ω => B ω k) μ) :
    (∀ i, (∫ ω, gridNoise d θ B ω i ∂μ) = 0) ∧
    (∫ ω, loss V g (gridNoise d θ B ω) ∂μ) =
      energy g + ∑ i, (d i ^ 2 * θ i * (1 - θ i)) * energy (V i) := by
  have h2 (i : I) : MemLp (fun ω => B ω i) 2 μ := by
    apply MemLp.of_bound (hB i).aestronglyMeasurable 1
    filter_upwards [hb] with ω h
    rcases h i with h | h <;> simp [h]
  have hi (i : I) := (h2 i).integrable (by norm_num)
  have hz (i : I) : (∫ ω, gridNoise d θ B ω i ∂μ) = 0 := by
    simp [gridNoise, integral_const_mul, integral_sub (hi i) (integrable_const _), hm]
  refine ⟨hz,independent_energy μ _ V g _ ?_ hz ?_ ?_⟩
  · intro i
    exact ((h2 i).sub (memLp_const (θ i))).const_mul (d i)
  · intro i
    have he : (fun ω => gridNoise d θ B ω i ^ 2) =ᵐ[μ]
        fun ω => d i ^ 2 * ((1-2*θ i) * B ω i + θ i ^ 2) := by
      filter_upwards [hb] with ω h
      unfold gridNoise
      rcases h i with h | h <;> rw [h] <;> ring
    rw [integral_congr_ae he, integral_const_mul, integral_add ((hi i).const_mul _)
      (integrable_const _), integral_const_mul, hm, integral_const, measureReal_univ_eq_one, one_smul]
    ring
  · intro i k h
    have ha (j : I) : Measurable (fun b : ℝ => d j * (b - θ j)) :=
      measurable_const.mul (measurable_id.sub measurable_const)
    exact (hind i k h).comp (ha i) (ha k)

end Laws

/-! ## Lemma 2.2

Write r for the offset from the lower grid point. For u in a centered cell,
the unclipped quantizer on r+u selects either 0 or d. It selects the lower
level at the midpoint. The half-open endpoint convention has zero boundary mass.
-/

def ditherError (d r u : ℝ) : ℝ := if u ≤ d/2-r then -r-u else d-r-u

theorem dither_measurable {A : Type*} [MeasurableSpace A] (d : ℝ) {r u : A → ℝ}
    (hr : Measurable r) (hu : Measurable u) : Measurable (fun x => ditherError d (r x) (u x)) :=
  Measurable.ite (measurableSet_le hu (measurable_const.sub hr))
    (hr.neg.sub hu) ((measurable_const.sub hr).sub hu)

/-- Reflection on the two sides of the rounding boundary preserves
Lebesgue measure on a cell, including r=0 and r=d. -/
theorem dither_integral {d r : ℝ} (hr : 0 ≤ r) (hrd : r ≤ d) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume (-d/2) (d/2)) :
    IntervalIntegrable (fun u => f (ditherError d r u)) volume (-d/2) (d/2) ∧
    (∫ u in (-d/2)..(d/2), f (ditherError d r u)) = ∫ u in (-d/2)..(d/2), f u := by
  let a := -d/2
  let c := d/2-r
  let b := d/2
  have hac : a ≤ c := by dsimp [a,c]; linarith
  have hcb : c ≤ b := by dsimp [b,c]; linarith
  have hab := hac.trans hcb
  have hL : IntervalIntegrable f volume a c :=
    hf.mono_set (by rw [Set.uIcc_of_le hac, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc le_rfl hcb)
  have hR : IntervalIntegrable f volume c b :=
    hf.mono_set (by rw [Set.uIcc_of_le hcb, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc hac le_rfl)
  have h₁ : -r - c = a := by dsimp [a,c]; ring
  have h₂ : -r - a = c := by dsimp [a,c]; ring
  have h₃ : d-r - b = c := by dsimp [b,c]; ring
  have h₄ : d-r - c = b := by dsimp [b,c]; ring
  let g := fun u => f (ditherError d r u)
  have hgl : Set.EqOn (fun u => f (-r-u)) g (Set.Ioc a c) := by
    intro x hx
    simp only [g, ditherError, if_pos (show x ≤ d/2-r from hx.2)]
  have hgr : Set.EqOn (fun u => f (d-r-u)) g (Set.Ioc c b) := by
    intro x hx
    simp only [g, ditherError, if_neg (show ¬x ≤ d/2-r from not_le.mpr hx.1)]
  have hleft : IntervalIntegrable g volume a c := by
    have h := hL.symm.comp_sub_left (-r)
    rw [h₁,h₂] at h
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hac] at h ⊢
    exact h.congr_fun hgl measurableSet_Ioc
  have hright : IntervalIntegrable g volume c b := by
    have h := hR.symm.comp_sub_left (d-r)
    rw [h₃,h₄] at h
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcb] at h ⊢
    exact h.congr_fun hgr measurableSet_Ioc
  refine ⟨hleft.trans hright, ?_⟩
  change (∫ u in a..b, g u) = ∫ u in a..b, f u
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright,
    ← intervalIntegral.integral_add_adjacent_intervals hL hR]
  have gl : (∫ u in a..c, g u) = (∫ u in a..c, f (-r-u)) :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun _ h =>
      (hgl (by rwa [Set.uIoc_of_le hac] at h)).symm)
  have gr : (∫ u in c..b, g u) = (∫ u in c..b, f (d-r-u)) :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun _ h =>
      (hgr (by rwa [Set.uIoc_of_le hcb] at h)).symm)
  rw [gl, gr, intervalIntegral.integral_comp_sub_left f, intervalIntegral.integral_comp_sub_left f,
    h₁, h₂, h₃, h₄]

section Dither
variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Definition of the centered uniform distribution via measurable test integrals. -/
def CellUniform (d : ℝ) (U : Ω → ℝ) : Prop :=
  Measurable U ∧ ∀ f : ℝ → ℝ, Measurable f → IntervalIntegrable f volume (-d/2) (d/2) →
    (∫ ω, f (U ω) ∂μ) = (∫ u in (-d/2)..(d/2), f u) / d

omit [IsProbabilityMeasure μ] in
theorem dither_uniform {d r : ℝ} {U : Ω → ℝ} (hU : CellUniform μ d U)
    (hr : 0 ≤ r) (hrd : r ≤ d) : CellUniform μ d (fun ω => ditherError d r (U ω)) := by
  refine ⟨dither_measurable d measurable_const hU.1, ?_⟩
  intro f hm hf
  have h := dither_integral hr hrd f hf
  rw [← h.2]
  exact hU.2 _ (hm.comp (dither_measurable d measurable_const measurable_id)) h.1

omit [IsProbabilityMeasure μ] in
theorem uniform_moments {d : ℝ} (hd : 0 < d) {U : Ω → ℝ} (hU : CellUniform μ d U) :
    MemLp U 2 μ ∧ (∫ ω, U ω ∂μ) = 0 ∧ (∫ ω, U ω ^ 2 ∂μ) = d^2/12 := by
  have hz := hU.2 (fun t => t) measurable_id (continuous_id.intervalIntegrable _ _)
  have hs := hU.2 (fun t => t ^ 2) (measurable_id.pow_const 2)
    ((continuous_id.pow 2).intervalIntegrable _ _)
  rw [integral_id] at hz
  rw [integral_pow] at hs
  have hs' : (∫ ω, U ω ^ 2 ∂μ) = d^2/12 := by
    rw [hs]
    field_simp
    ring
  refine ⟨?_, hz.trans ?_, hs'⟩
  · rw [memLp_two_iff_integrable_sq hU.1.aestronglyMeasurable]
    by_contra hn
    rw [integral_undef hn] at hs'
    exact (ne_of_gt (show 0 < d^2/12 by positivity)) hs'.symm
  · ring

/-- Equation (4) for a joint law of independent uniform errors. -/
theorem integral_dither (V : I → P → ℝ) (Δ : I → ℝ) (hd : ∀ i, 0 < Δ i) (X : Ω → I → ℝ)
    (hX : ∀ i, CellUniform μ (Δ i) (fun ω => X ω i))
    (hind : ∀ i k, i ≠ k → IndepFun (fun ω => X ω i) (fun ω => X ω k) μ) :
    (∫ ω, loss V 0 (X ω) ∂μ) = (∑ i, Δ i ^ 2 * energy (V i)) / 12 := by
  have hm (i : I) := uniform_moments μ (hd i) (hX i)
  rw [independent_energy μ X V 0 (fun i => Δ i ^ 2 / 12) (fun i => (hm i).1)
    (fun i => (hm i).2.1) (fun i => (hm i).2.2) hind,
    show energy (0 : P → ℝ) = 0 by simp [energy], zero_add, Finset.sum_div]
  apply sum_congr rfl
  intro i _
  ring

theorem unclipped_dither (V : I → P → ℝ) (Δ r : I → ℝ) (hd : ∀ i, 0 < Δ i)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ Δ i) (U : Ω → I → ℝ)
    (hU : ∀ i, CellUniform μ (Δ i) (fun ω => U ω i))
    (hind : ∀ i k, i ≠ k → IndepFun (fun ω => U ω i) (fun ω => U ω k) μ) :
    (∫ ω, loss V 0 (fun i => ditherError (Δ i) (r i) (U ω i)) ∂μ) =
      (∑ i, Δ i ^ 2 * energy (V i)) / 12 := by
  apply integral_dither μ V Δ hd _
  · exact fun i => dither_uniform μ (hU i) (hr i).1 (hr i).2
  · intro i k h
    have ha (j : I) : Measurable (ditherError (Δ j) (r j)) :=
      dither_measurable (Δ j) measurable_const measurable_id
    exact (hind i k h).comp (ha i) (ha k)

omit [IsProbabilityMeasure μ] in
theorem cell_event {d : ℝ} (hd : 0 < d) {U : Ω → ℝ} (hU : CellUniform μ d U)
    (t : Set ℝ) (ht : MeasurableSet t) :
    μ.real (U ⁻¹' t) = (∫ u in (-d/2)..(d/2), t.indicator (1 : ℝ → ℝ) u) / d := by
  have hh : IntervalIntegrable (t.indicator (1 : ℝ → ℝ)) volume (-d/2) (d/2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show -d/2 ≤ d/2 by linarith)]
    have hi : IntegrableOn (1 : ℝ → ℝ) (Set.Ioc (-d/2) (d/2)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (show -d/2 ≤ d/2 by linarith)).mp
        (continuous_const.intervalIntegrable _ _)
    exact hi.indicator ht
  rw [← hU.2 _ (measurable_one.indicator ht) hh, ← integral_indicator_one (hU.1 ht)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => Set.indicator_comp_right (s := t) (g := (1 : ℝ → ℝ)) (x := ω) U)

/-- For an arbitrary input distribution and an independent source of uniform dither,
the error retains the dither law and is independent of the entire input.
The measurable function r extracts the input's offset in its grid cell. -/
theorem dither_input_independent {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] {d : ℝ} (hd : 0 < d)
    {U : Ω → ℝ} (hU : CellUniform μ d U)
    {r : A → ℝ} (hm : Measurable r) (hr : ∀ x, 0 ≤ r x ∧ r x ≤ d) :
    let E := fun p : A × Ω => ditherError d (r p.1) (U p.2)
    (ν.prod μ).map E = μ.map U ∧ IndepFun Prod.fst E (ν.prod μ) := by
  intro E
  have hE : Measurable E :=
    dither_measurable d (hm.comp measurable_fst) (hU.1.comp measurable_snd)
  have hprod (s : Set A) (t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      (ν.prod μ) (Prod.fst ⁻¹' s ∩ E ⁻¹' t) = ν s * μ (U ⁻¹' t) := by
    rw [← Measure.prod_prod, Measure.prod_apply ((measurable_fst hs).inter (hE ht)),
      Measure.prod_apply (hs.prod (hU.1 ht))]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ s
    · have h₁ : Prod.mk x ⁻¹' (Prod.fst ⁻¹' s ∩ E ⁻¹' t) =
          (fun ω => ditherError d (r x) (U ω)) ⁻¹' t := by ext ω; simp [hx,E]
      have h₂ : Prod.mk x ⁻¹' (s ×ˢ (U ⁻¹' t)) = U ⁻¹' t := by ext ω; simp [hx]
      rw [h₁,h₂]
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top μ _)).mp
        ((cell_event μ hd (dither_uniform μ hU (hr x).1 (hr x).2) t ht).trans
          (cell_event μ hd hU t ht).symm)
    · have h₁ : Prod.mk x ⁻¹' (Prod.fst ⁻¹' s ∩ E ⁻¹' t) = ∅ := by ext ω; simp [hx]
      have h₂ : Prod.mk x ⁻¹' (s ×ˢ (U ⁻¹' t)) = ∅ := by ext ω; simp [hx]
      rw [h₁,h₂]
  have hdist (t : Set ℝ) (ht : MeasurableSet t) :
      (ν.prod μ) (E ⁻¹' t) = μ (U ⁻¹' t) := by
    simpa using hprod Set.univ t MeasurableSet.univ ht
  constructor
  · ext t ht
    rw [Measure.map_apply hE ht, Measure.map_apply hU.1 ht, hdist t ht]
  · rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have he : (Prod.fst : A × Ω → A) ⁻¹' s = s ×ˢ (Set.univ : Set Ω) := by ext p; simp
    rw [hprod s t hs ht, hdist t ht, he, Measure.prod_prod, measure_univ, mul_one]

theorem dither_common_step (V : I → P → ℝ) (d : ℝ) (hd : 0 < d)
    (r : I → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ d) (U : Ω → I → ℝ)
    (hU : ∀ i, CellUniform μ d (fun ω => U ω i))
    (hind : ∀ i k, i ≠ k → IndepFun (fun ω => U ω i) (fun ω => U ω k) μ) :
    (∫ ω, loss V 0 (fun i => ditherError d (r i) (U ω i)) ∂μ) = d^2/12 * total V := by
  rw [unclipped_dither μ V (fun _ => d) r (fun _ => hd) hr U hU hind, ← Finset.mul_sum]
  unfold total
  ring

end Dither

/-! ## Cached completion

A scalar arithmetic work model counts one unit per addition, subtraction or
multiplication. A dot product is accumulated into the intercept with two
operations per term. In one candidate, per output entry, subtract, multiply,
and add to form the new residual, then square and accumulate. Both candidates
are retained until the comparison. Selecting a vector and updating an index
are data movements. The comparison is counted separately from real arithmetic.
-/

def residual (V : I → P → ℝ) (a : P → ℝ) (x : I → ℝ) (j : P) : ℝ :=
  a j + imageVec V x j

def trial (g v : P → ℝ) (t b : ℝ) : P → ℝ :=
  fun j => g j + (b-t) * v j

section Cached
variable [LinearOrder I]

omit [Fintype P] in
theorem residual_invariant (V : I → P → ℝ) (a : P → ℝ) (x : I → ℝ) (i : I) (b : ℝ) :
    trial (residual V a x) (V i) (x i) b = residual V a (Function.update x i b) := by
  funext j
  simp only [trial, residual, update_image, add_assoc]

/-- Two residuals are computed. Only the selected one is carried forward. -/
def cachedStep (V : I → P → ℝ) (i : I) (x : I → ℝ) (g : P → ℝ) : (I → ℝ) × (P → ℝ) :=
  let l := trial g (V i) (x i) 0
  let u := trial g (V i) (x i) 1
  if energy l ≤ energy u then (Function.update x i 0,l) else (Function.update x i 1,u)

theorem cachedStep_eq (V : I → P → ℝ) (a : P → ℝ) (x : I → ℝ) (i : I) :
    cachedStep V i x (residual V a x) =
      let w := Function.update x i (choice V a x i)
      (w,residual V a w) := by
  simp only [cachedStep,residual_invariant,choice,loss,residual]
  split_ifs <;> first | rfl | contradiction

/-- The third returned component is the arithmetic counter. -/
def cachedScan (V : I → P → ℝ) : List I → (I → ℝ) → (P → ℝ) → (I → ℝ) × (P → ℝ) × ℕ
  | [], x, g => (x,g,0)
  | i::is, x, g =>
    let s := cachedStep V i x g
    let r := cachedScan V is s.1 s.2
    (r.1,r.2.1,2*(5*Fintype.card P) + r.2.2)

omit [Fintype I] in
theorem scan_work (V : I → P → ℝ) (s : List I) (x : I → ℝ) (g : P → ℝ) :
    (cachedScan V s x g).2.2 = 10 * s.length * Fintype.card P := by
  induction s generalizing x g with
  | nil => simp [cachedScan]
  | cons i s ih =>
    simp only [cachedScan, ih, List.length_cons]
    ring

/-- Simultaneous induction proves the residual invariant, agreement outside
the processed set and the conditional-expectation bound. -/
theorem scan_correct (V : I → P → ℝ) (a : P → ℝ) (s : List I) (hs : s.Nodup)
    (x : I → ℝ) (hx : Box x) :
    let r := cachedScan V s x (residual V a x)
    r.2.1 = residual V a r.1 ∧ (∀ i ∈ s.toFinset, r.1 i = 0 ∨ r.1 i = 1) ∧
      (∀ i, i ∉ s.toFinset → r.1 i = x i) ∧
      loss V a r.1 ≤ loss V a x + ∑ i ∈ s.toFinset, x i * (1-x i) * energy (V i) := by
  induction s generalizing x with
  | nil => simp [cachedScan]
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hs
    have hit : i ∉ s.toFinset := by simpa using hi
    let w := Function.update x i (choice V a x i)
    have hwi : w i = choice V a x i := Function.update_self ..
    have hwk : ∀ k, k ≠ i → w k = x k := fun _ hk => Function.update_of_ne hk ..
    have hw : Box w := by
      intro k
      by_cases he : k = i
      · subst k
        rw [hwi]
        rcases choice_endpoint V a x i with h | h <;> rw [h] <;> norm_num
      · rw [hwk k he]
        exact hx k
    obtain ⟨hg,hz,hfix,hcost⟩ := ih hs w hw
    simp only [cachedScan,cachedStep_eq,List.toFinset_cons]
    refine ⟨hg, ?_, ?_, ?_⟩
    · intro k hk
      rcases mem_insert.mp hk with hki | hks
      · subst k
        have hf := (hfix i hit).trans hwi
        exact Or.imp (fun h => hf.trans h) (fun h => hf.trans h) (choice_endpoint V a x i)
      · exact hz k hks
    · intro k hk
      simp only [mem_insert, not_or] at hk
      exact (hfix k hk.2).trans (hwk k hk.1)
    · have he : (∑ k ∈ s.toFinset, w k * (1-w k) * energy (V k)) =
          ∑ k ∈ s.toFinset, x k * (1-x k) * energy (V k) := by
        apply sum_congr rfl
        intro k hk
        have hki : k ≠ i := by rintro rfl; exact hit hk
        rw [hwk k hki]
      rw [he] at hcost
      rw [sum_insert hit, ← add_assoc]
      exact hcost.trans (add_le_add_right (choice_bound V a x hx i) _)

/-- Algorithm 2, processing fractional indices in increasing order. -/
def cachedComplete (V : I → P → ℝ) (a : P → ℝ) (x : I → ℝ) :
    (I → ℝ) × (P → ℝ) × ℕ :=
  let r := cachedScan V ((fractional x).sort (· ≤ ·)) x (residual V a x)
  (r.1,r.2.1,2*Fintype.card I*Fintype.card P + r.2.2)

theorem completion_work (V : I → P → ℝ) (a : P → ℝ) (x : I → ℝ) :
    (cachedComplete V a x).2.2 = (2*Fintype.card I + 10*(fractional x).card)*Fintype.card P ∧
    (cachedComplete V a x).2.2 ≤ 10*(Fintype.card I + (fractional x).card)*Fintype.card P := by
  simp only [cachedComplete, scan_work, length_sort]
  constructor
  · ring
  · rw [← add_mul]
    apply Nat.mul_le_mul_right
    omega

/-- Lemma 3.2, both inequalities in (8) for the specified procedure. -/
theorem cached_complete_correct (V : I → P → ℝ) (a : P → ℝ) (x : I → ℝ) (hx : Box x) :
    let r := cachedComplete V a x
    r.2.1 = residual V a r.1 ∧ Binary r.1 ∧ (∀ i, i ∉ fractional x → r.1 i = x i) ∧
      loss V a r.1 ≤ loss V a x + ∑ i ∈ fractional x, x i * (1-x i) * energy (V i) ∧
      loss V a r.1 ≤ loss V a x + (∑ i ∈ fractional x, energy (V i)) / 4 := by
  have h := scan_correct V a _ (sort_nodup (· ≤ ·) (fractional x)) x hx
  simp only [sort_toFinset] at h
  obtain ⟨hg,hz,hfix,hcost⟩ := h
  simp only [cachedComplete]
  refine ⟨hg, ?_, hfix, hcost, hcost.trans (add_le_add_left ?_ _)⟩
  · intro i
    by_cases hi : i ∈ fractional x
    · exact hz i hi
    · rw [hfix i hi]
      exact outside_binary hx hi
  · rw [Finset.sum_div]
    apply sum_le_sum
    intro i _
    linarith [mul_le_mul_of_nonneg_right (quarter (x i)) (energy_nonneg (V i))]

end Cached

/-! ## One-flip metric descent

Each pair l i, u i is a pair of signed errors, with fixed coordinates
represented by equal endpoints or excluded from the active set. The tolerance
is absolute and nonnegative. At zero tolerance the result is a local minimum.
-/

section Greedy
variable [LinearOrder I]

def nearestBits (l u : I → ℝ) (i : I) : Bool := decide (|u i| < |l i|)

def colError (l u : I → ℝ) (b : I → Bool) (i : I) : ℝ := if b i then u i else l i

omit [Fintype I] [LinearOrder I] in
theorem nearestBits_min (l u : I → ℝ) (b : I → Bool) (i : I) :
    |colError l u (nearestBits l u) i| ≤ |colError l u b i| := by
  unfold nearestBits colError
  simp only [decide_eq_true_eq]
  split_ifs <;> first | exact le_rfl | exact le_of_lt (by assumption) | exact le_of_not_gt (by assumption)

def toggleBit (b : I → Bool) (i : I) : I → Bool := Function.update b i (!b i)

def changeBy (l u : I → ℝ) (b : I → Bool) (i : I) : ℝ :=
  colError l u (toggleBit b i) i - colError l u b i

def flipScore (M : I → I → ℝ) (l u : I → ℝ) (b : I → Bool) (q : I → ℝ) (i : I) : ℝ :=
  2 * changeBy l u b i * q i + (changeBy l u b i)^2 * M i i

def gradientStep (M : I → I → ℝ) (l u : I → ℝ) (b : I → Bool) (q : I → ℝ) (i k : I) : ℝ :=
  q k + changeBy l u b i * M i k

omit [Fintype I] in
theorem toggle_error (l u : I → ℝ) (b : I → Bool) (i : I) :
    colError l u (toggleBit b i) =
      Function.update (colError l u b) i (colError l u b i + changeBy l u b i) := by
  funext k
  by_cases h : k = i
  · subst k
    rw [Function.update_self]
    unfold changeBy
    ring
  · simp [Function.update_of_ne h, colError, toggleBit]

theorem gradient_exact (M : I → I → ℝ) (l u : I → ℝ) (b : I → Bool) (i : I) :
    gradientStep M l u b (imageVec M (colError l u b)) i =
      imageVec M (colError l u (toggleBit b i)) := by
  funext k
  rw [toggle_error, update_image, add_sub_cancel_left]
  rfl

theorem score_exact (M : I → I → ℝ) (hsym : ∀ i k, M i k = M k i) (l u : I → ℝ)
    (b : I → Bool) (i : I) :
    flipScore M l u b (imageVec M (colError l u b)) i =
      quad M (colError l u (toggleBit b i)) - quad M (colError l u b) := by
  rw [toggle_error, flip_increment M hsym]
  rfl

/-- A legal flip is uniquely specified by the score, tolerance and tie convention. -/
def Preferred (s : Finset I) (δ : I → ℝ) (τ : ℝ) (i : I) : Prop :=
  i ∈ s ∧ δ i < -τ ∧ ∀ k ∈ s, δ i ≤ δ k ∧ (δ i = δ k → i ≤ k)

omit [Fintype I] in
theorem preferred_unique {s : Finset I} {δ : I → ℝ} {τ : ℝ} {i k : I}
    (hi : Preferred s δ τ i) (hk : Preferred s δ τ k) : i = k := by
  have ha := hi.2.2 k hk.1
  have hb := hk.2.2 i hi.1
  exact le_antisymm (ha.2 (le_antisymm ha.1 hb.1)) (hb.2 (le_antisymm hb.1 ha.1))

omit [Fintype I] in
theorem preferred_exists (s : Finset I) (δ : I → ℝ) (τ : ℝ) (i : I) (hi : i ∈ s)
    (h : δ i < -τ) : ∃ j, Preferred s δ τ j := by
  obtain ⟨k,hk,hmin⟩ := exists_min_image s δ ⟨i,hi⟩
  let t := s.filter fun j => δ j = δ k
  have ht : t.Nonempty := ⟨k,mem_filter.mpr ⟨hk,rfl⟩⟩
  have hj := mem_filter.mp (t.min'_mem ht)
  refine ⟨t.min' ht,hj.1,?_,?_⟩
  · rw [hj.2]
    exact (hmin i hi).trans_lt h
  · intro j hjs
    rw [hj.2]
    exact ⟨hmin j hjs,fun he => t.min'_le j (mem_filter.mpr ⟨hjs,he.symm⟩)⟩

/-- Fuel counts rescans including the last scan. Exact real comparisons use
classical decisions. The chosen witness is unique by preferred_unique. -/
def greedyLoop (s : Finset I) (M : I → I → ℝ) (l u : I → ℝ) (τ : ℝ) :
    ℕ → (I → Bool) → (I → ℝ) → (I → Bool) × (I → ℝ)
  | 0, b, q => (b,q)
  | n+1, b, q => by
    classical
    exact if h : ∃ i, Preferred s (flipScore M l u b q) τ i then
      greedyLoop s M l u τ n (toggleBit b h.choose) (gradientStep M l u b q h.choose)
    else (b,q)

/-- Count strictly cheaper assignments. Equal-cost states do not increase the bound. -/
def cheaper (f : (I → Bool) → ℝ) (b : I → Bool) : Finset (I → Bool) :=
  univ.filter (fun c => f c < f b)

theorem cheaper_strict (f : (I → Bool) → ℝ) (b c : I → Bool) (h : f c < f b) :
    (cheaper f c).card < (cheaper f b).card := by
  apply card_lt_card
  refine ⟨fun x hx => mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hx).2).trans h⟩, ?_⟩
  intro hin
  exact lt_irrefl (f c) (mem_filter.mp (hin (mem_filter.mpr ⟨mem_univ c,h⟩))).2

theorem greedy_correct (s : Finset I) (M : I → I → ℝ) (hsym : ∀ i k, M i k = M k i)
    (l u : I → ℝ) (τ : ℝ) (ht : 0 ≤ τ) (n : ℕ) (b : I → Bool)
    (hn : (cheaper (fun c => quad M (colError l u c)) b).card < n) :
    let r := greedyLoop s M l u τ n b (imageVec M (colError l u b))
    r.2 = imageVec M (colError l u r.1) ∧
    (∀ i, i ∉ s → r.1 i = b i) ∧
    quad M (colError l u r.1) ≤ quad M (colError l u b) ∧
    ∀ i ∈ s, quad M (colError l u r.1) ≤ quad M (colError l u (toggleBit r.1 i)) + τ := by
  classical
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    rw [greedyLoop]
    split_ifs with h
    · have hi := h.choose_spec
      have hd := hi.2.1
      rw [score_exact M hsym] at hd
      have hdec : quad M (colError l u (toggleBit b h.choose)) < quad M (colError l u b) := by
        linarith
      have hlt := cheaper_strict (fun c => quad M (colError l u c)) b (toggleBit b h.choose) hdec
      have hnext := ih (toggleBit b h.choose) (lt_of_lt_of_le hlt (Nat.le_of_lt_succ hn))
      rw [gradient_exact]
      refine ⟨hnext.1,?_,hnext.2.2.1.trans hdec.le,hnext.2.2.2⟩
      intro i his
      exact (hnext.2.1 i his).trans (Function.update_of_ne (show i ≠ h.choose by
        rintro rfl; exact his hi.1) _ _)
    · refine ⟨rfl,fun _ _ => rfl,le_rfl,?_⟩
      intro i his
      have hh := not_lt.mp (fun hi => h (preferred_exists s _ _ i his hi))
      rw [score_exact M hsym] at hh
      dsimp
      linarith

def metricDescent (s : Finset I) (M : I → I → ℝ) (l u : I → ℝ) (τ : ℝ) :
    (I → Bool) × (I → ℝ) :=
  greedyLoop s M l u τ (2 ^ Fintype.card I) (nearestBits l u)
    (imageVec M (colError l u (nearestBits l u)))

/-- Algorithm 4 returns an assignment with no improvement exceeding the tolerance.
The final gradient is exact and fixed indices retain their nearest values. -/
theorem metric_descent_local (s : Finset I) (M : I → I → ℝ) (hsym : ∀ i k, M i k = M k i)
    (l u : I → ℝ) (τ : ℝ) (ht : 0 ≤ τ) :
    let r := metricDescent s M l u τ
    r.2 = imageVec M (colError l u r.1) ∧
    (∀ i, i ∉ s → r.1 i = nearestBits l u i) ∧
    quad M (colError l u r.1) ≤ quad M (colError l u (nearestBits l u)) ∧
    ∀ i ∈ s, quad M (colError l u r.1) ≤ quad M (colError l u (toggleBit r.1 i)) + τ := by
  apply greedy_correct s M hsym l u τ ht
  have hcard : (univ : Finset (I → Bool)).card = 2 ^ Fintype.card I := by
    simp [Fintype.card_fun]
  rw [← hcard]
  exact card_lt_card (filter_ssubset.mpr ⟨nearestBits l u, mem_univ _, lt_irrefl _⟩)

end Greedy

/-! ## Ordered Gaussian elimination for Algorithm 1

The columns of the system are rows of V. A first free column is the first
prefix that admits a dependence. The null vector is zero on all later
columns, equals one at the free column, and has the pivot coordinates found
by back substitution. Elimination on the entire array avoids submatrix casts.
-/

section Elimination
variable [LinearOrder I] [LinearOrder P]

def RelationOn (V : I → P → ℝ) (s : List I) (h : I → ℝ) : Prop :=
  (∃ i, h i ≠ 0) ∧ (∀ i, i ∉ s → h i = 0) ∧ imageVec V h = 0

def FirstFree (V : I → P → ℝ) (s : List I) (h : I → ℝ) : Prop :=
  RelationOn V s h ∧ ∃ f ∈ s, h f = 1 ∧ (∀ k, f < k → h k = 0) ∧
    ∀ y, RelationOn V s y → ∃ k, f ≤ k ∧ y k ≠ 0

def eliminate (V : I → P → ℝ) (i : I) (j : P) (k : I) (p : P) : ℝ :=
  V k p - (V k j / V i j) * V i p

def backSub (V : I → P → ℝ) (i : I) (j : P) (h : I → ℝ) : I → ℝ :=
  Function.update h i (-(imageVec V h j / V i j))

omit [LinearOrder I] [LinearOrder P] [Fintype P] in
theorem elimination_identity (V : I → P → ℝ) (i : I) (j p : P) (h : I → ℝ) :
    imageVec (eliminate V i j) h p =
      imageVec V h p - (imageVec V h j / V i j) * V i p := by
  unfold imageVec eliminate
  rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

omit [LinearOrder P] [Fintype P] in
theorem project_relation (V : I → P → ℝ) (s : List I) (i : I) (j : P) (hp : V i j ≠ 0)
    (y : I → ℝ) (hy : RelationOn V (i::s) y) :
    RelationOn (eliminate V i j) s (Function.update y i 0) := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hz
    have hu : Function.update y i 0 = (0 : I → ℝ) := funext hz
    have he := update_image V y i 0 j
    rw [hu, hy.2.2, show imageVec V 0 j = 0 by simp [imageVec]] at he
    simp only [Pi.zero_apply, zero_sub, zero_add, neg_mul, eq_neg_iff_add_eq_zero,
      zero_add] at he
    have hi : y i = 0 := (mul_eq_zero.mp he).resolve_right hp
    obtain ⟨k,hk⟩ := hy.1
    by_cases hki : k = i
    · exact hk (hki ▸ hi)
    · exact hk (by simpa only [Function.update_of_ne hki] using hz k)
  · intro k hk
    by_cases hki : k = i
    · subst k
      exact Function.update_self ..
    · rw [Function.update_of_ne hki]
      exact hy.2.1 k (by simp [hki,hk])
  · funext p
    rw [update_image, elimination_identity, hy.2.2]
    simp [eliminate, div_self hp]

omit [LinearOrder P] [Fintype P] in
theorem lift_first_free (V : I → P → ℝ) (s : List I) (i : I) (j : P)
    (hp : V i j ≠ 0) (hi : ∀ k ∈ s, i < k)
    (h : I → ℝ) (hh : FirstFree (eliminate V i j) s h) :
    FirstFree V (i::s) (backSub V i j h) := by
  obtain ⟨hr,f,hfs,hf,hgt,hminimal⟩ := hh
  have hif := hi f hfs
  have hf' : backSub V i j h f = 1 := by
    rw [backSub, Function.update_of_ne hif.ne', hf]
  refine ⟨⟨⟨f,by rw [hf']; exact one_ne_zero⟩,?_,?_⟩,
    f,List.mem_cons_of_mem _ hfs,hf',?_,?_⟩
  · intro k hk
    simp only [List.mem_cons, not_or] at hk
    rw [backSub, Function.update_of_ne hk.1, hr.2.1 k hk.2]
  · have hzi := hr.2.1 i (fun hi' => lt_irrefl i (hi i hi'))
    funext p
    have he := congrFun hr.2.2 p
    rw [elimination_identity] at he
    rw [backSub, update_image, hzi, sub_zero, neg_mul, ← sub_eq_add_neg]
    exact he
  · intro k hk
    rw [backSub, Function.update_of_ne (hif.trans hk).ne', hgt k hk]
  · intro y hy
    obtain ⟨k,hfk,hk⟩ := hminimal _ (project_relation V s i j hp y hy)
    rw [Function.update_of_ne (hif.trans_le hfk).ne'] at hk
    exact ⟨k,hfk,hk⟩

/-- Charge one pivot as |I| row factors with 2|P| operations each after
one division, followed by a dot product, division and negation. -/
def pivotWork (n p : ℕ) := n * (1 + 2*p) + (2*n + 2)

def gaussDirection : List I → (I → P → ℝ) → (I → ℝ) × ℕ
  | [], _ => (0,0)
  | i::s, V =>
    let choices := univ.filter fun j => V i j ≠ 0
    if hp : choices.Nonempty then
      let j := choices.min' hp
      let out := gaussDirection s (eliminate V i j)
      (backSub V i j out.1,pivotWork (Fintype.card I) (Fintype.card P) + out.2)
    else (Function.update 0 i 1,0)

theorem gauss_work (s : List I) (V : I → P → ℝ) :
    (gaussDirection s V).2 ≤ s.length * pivotWork (Fintype.card I) (Fintype.card P) := by
  induction s generalizing V with
  | nil => simp [gaussDirection]
  | cons i s ih =>
    rw [gaussDirection,List.length_cons,add_mul,one_mul]
    dsimp only
    split_ifs
    · rw [add_comm (s.length * _)]
      exact Nat.add_le_add_left (ih _) _
    · exact Nat.zero_le _

theorem gauss_first_free (s : List I) (V : I → P → ℝ) (hs : s.Pairwise (· < ·))
    (hd : ∃ h, RelationOn V s h) : FirstFree V s (gaussDirection s V).1 := by
  induction s generalizing V with
  | nil =>
    obtain ⟨h,⟨k,hk⟩,hzero,_⟩ := hd
    exact False.elim (hk (hzero k (by simp)))
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.pairwise_cons.mp hs
    rw [gaussDirection]
    dsimp only
    split_ifs with hp
    · have hj := (mem_filter.mp (min'_mem _ hp)).2
      apply lift_first_free V s i _ hj hi
      obtain ⟨y,hy⟩ := hd
      exact ih _ hs ⟨_,project_relation V s i _ hj y hy⟩
    · have hzero (j : P) : V i j = 0 := by
        by_contra hn
        exact hp ⟨j,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
      refine ⟨⟨⟨i,by simp⟩,?_,?_⟩,i,by simp,by simp,?_,?_⟩
      · intro k hk
        simp only [List.mem_cons,not_or] at hk
        simp [Function.update_of_ne hk.1]
      · funext p
        rw [update_image]
        simp [hzero,imageVec]
      · intro k hk
        simp [Function.update_of_ne hk.ne']
      · intro y hy
        obtain ⟨k,hk⟩ := hy.1
        have hkm : k ∈ i::s := by by_contra hn; exact hk (hy.2.1 k hn)
        refine ⟨k,?_,hk⟩
        rcases List.mem_cons.mp hkm with h | h
        · exact h.ge
        · exact (hi k h).le

def live (h : I → ℝ) : Finset I := univ.filter fun i => h i ≠ 0

def orient (h : I → ℝ) : I → ℝ :=
  if hn : (live h).Nonempty then
    if 0 < h ((live h).min' hn) then h else -h
  else h

omit [LinearOrder P] [Fintype P] in
theorem orient_relation (V : I → P → ℝ) (s : List I) (h : I → ℝ) (hr : RelationOn V s h) :
    RelationOn V s (orient h) ∧ ∃ i, 0 < orient h i ∧ ∀ k, k < i → orient h k = 0 := by
  obtain ⟨⟨j,hj⟩,hs,hv⟩ := hr
  have hn : (live h).Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let i := (live h).min' hn
  have hi : h i ≠ 0 := (mem_filter.mp (min'_mem _ hn)).2
  have hz (k : I) (hk : k < i) : h k = 0 := by
    by_contra hne
    exact (not_le.mpr hk) ((live h).min'_le k (mem_filter.mpr ⟨mem_univ _,hne⟩))
  rw [orient,dif_pos hn]
  split_ifs with hp
  · exact ⟨⟨⟨j,hj⟩,hs,hv⟩,i,hp,hz⟩
  · refine ⟨⟨⟨j,by simpa using hj⟩,?_,?_⟩,i,neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hp) hi),?_⟩
    · intro k hk
      simp [hs k hk]
    · funext p
      have he := congrFun hv p
      simpa [imageVec,Finset.sum_neg_distrib] using congrArg Neg.neg he
    · intro k hk
      simp [hz k hk]

def firstIndices (r : ℕ) (x : I → ℝ) : List I := ((fractional x).sort (· ≤ ·)).take (r+1)

omit [LinearOrder P] [Fintype P] in
theorem first_indices_dep (V : I → P → ℝ) {r : ℕ} (hr : RankAtMost V r)
    (x : I → ℝ) (hm : r < (fractional x).card) :
    ∃ h, RelationOn V (firstIndices r x) h := by
  let s := firstIndices r x
  have hn : s.Nodup := List.Pairwise.take (sort_nodup _ _)
  have hc : s.toFinset.card = r+1 := by
    rw [List.toFinset_card_of_nodup hn]
    simp only [s,firstIndices,List.length_take,length_sort,min_eq_left (show r+1 ≤ (fractional x).card from hm)]
  obtain ⟨h,hk,hz,hv⟩ := hr s.toFinset (by omega)
  exact ⟨h,hk,fun k he => hz k (by simpa using he),hv⟩

def direction (V : I → P → ℝ) (r : ℕ) (x : I → ℝ) : I → ℝ :=
  orient (gaussDirection (firstIndices r x) V).1

theorem direction_correct (V : I → P → ℝ) {r : ℕ} (hr : RankAtMost V r)
    (x : I → ℝ) (hm : r < (fractional x).card) :
    let h := direction V r x
    imageVec V h = 0 ∧ (∀ i, i ∉ fractional x → h i = 0) ∧
      ∃ i, 0 < h i ∧ ∀ k, k < i → h k = 0 := by
  have hs : (firstIndices r x).Pairwise (· < ·) := List.Pairwise.take (sort_sorted_lt _)
  have hg := gauss_first_free _ V hs (first_indices_dep V hr x hm)
  obtain ⟨hr,hfirst⟩ := orient_relation _ _ _ hg.1
  refine ⟨hr.2.2,?_,hfirst⟩
  intro i hi
  apply hr.2.1
  intro h
  exact hi ((mem_sort _).mp (List.mem_of_mem_take h))

def stepLength (x h : I → ℝ) : ℝ :=
  if hn : (live h).Nonempty then (live h).inf' hn (fun i => wall (x i) (h i)) else 0

theorem wall_largest {x h t : ℝ} (hh : h ≠ 0) (ht : 0 ≤ x+t*h ∧ x+t*h ≤ 1) :
    t ≤ wall x h := by
  unfold wall
  split_ifs with hp
  · rw [le_div_iff₀ hp]
    linarith
  · have hn := lt_of_le_of_ne (not_lt.mp hp) hh
    rw [le_div_iff₀ (neg_pos.mpr hn)]
    linarith

omit [LinearOrder I] in
theorem maximal_step (x h : I → ℝ) (hx : Box x)
    (hs : ∀ i, i ∉ fractional x → h i = 0) (hn : ∃ i, 0 < h i) :
    let t := stepLength x h
    let y := fun i => x i + t*h i
    0 < t ∧ (∀ u, Box (fun i => x i + u*h i) → u ≤ t) ∧
    Box y ∧ (fractional y).card < (fractional x).card ∧
    ∀ i, i ∉ fractional x → y i = x i := by
  obtain ⟨j,hj⟩ := hn
  have hne : (live h).Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj.ne'⟩⟩
  obtain ⟨m,hm,he⟩ := exists_mem_eq_inf' hne (fun i => wall (x i) (h i))
  have hm' : h m ≠ 0 := (mem_filter.mp hm).2
  have hf : m ∈ fractional x := by by_contra h; exact hm' (hs m h)
  rw [stepLength,dif_pos hne,he]
  let t := wall (x m) (h m)
  let y := fun i => x i + t*h i
  have ht : 0 < t := wall_pos ((mem_fractional x m).mp hf) hm'
  have fixed (i : I) (hi : i ∉ fractional x) : y i = x i := by simp [y,hs i hi]
  refine ⟨ht,fun u hu => wall_largest hm' (hu m), ?_, ?_, fixed⟩
  · intro i
    by_cases hi : h i = 0
    · simpa [hi] using hx i
    · apply wall_feasible (hx i) ht.le hi
      unfold t
      rw [← he]
      exact inf'_le (fun k => wall (x k) (h k)) (show i ∈ live h from mem_filter.mpr ⟨mem_univ i,hi⟩)
  · apply card_lt_card
    refine ⟨?_,?_⟩
    · intro i hi
      apply Classical.byContradiction
      intro hno
      have hz := (mem_fractional y i).mp hi
      rw [fixed i hno] at hz
      exact hno ((mem_fractional x i).mpr hz)
    · intro h
      have hz := (mem_fractional y m).mp (h hf)
      have hw : y m = 0 ∨ y m = 1 := wall_hit hm'
      rcases hw with he | he <;> linarith [hz.1,hz.2]

def advance (V : I → P → ℝ) (r : ℕ) (x : I → ℝ) : I → ℝ :=
  let h := direction V r x
  let t := stepLength x h
  fun i => x i + t*h i

theorem advance_correct (V : I → P → ℝ) {r : ℕ} (hr : RankAtMost V r)
    (x : I → ℝ) (hx : Box x) (hm : r < (fractional x).card) :
    let y := advance V r x
    Box y ∧ imageVec V y = imageVec V x ∧ (fractional y).card < (fractional x).card ∧
      ∀ i, i ∉ fractional x → y i = x i := by
  obtain ⟨hv,hs,⟨i,hi,_⟩⟩ := direction_correct V hr x hm
  have hp := maximal_step x _ hx hs ⟨i,hi⟩
  exact ⟨hp.2.2.1,null_image V x _ _ hv,hp.2.2.2⟩

/-- A pass reserves up to five operations per coordinate beyond elimination,
one for a possible sign change, two for a wall distance and two for the update.
Comparisons, sorting indices, and data movement are excluded. -/
def reduceOrdered (V : I → P → ℝ) (r : ℕ) : ℕ → (I → ℝ) → (I → ℝ) × ℕ
  | 0,x => (x,0)
  | n+1,x =>
    if r < (fractional x).card then
      let z := reduceOrdered V r n (advance V r x)
      (z.1,(gaussDirection (firstIndices r x) V).2 + 5*Fintype.card I + z.2)
    else (x,0)

theorem reduction_work (V : I → P → ℝ) (r n : ℕ) (x : I → ℝ) :
    (reduceOrdered V r n x).2 ≤
      n * (Fintype.card I * (pivotWork (Fintype.card I) (Fintype.card P) + 5)) := by
  induction n generalizing x with
  | zero => simp [reduceOrdered]
  | succ n ih =>
    rw [reduceOrdered, Nat.succ_mul n, add_comm (n * _)]
    split_ifs
    · have hl : (firstIndices r x).length ≤ Fintype.card I := by
        simp only [firstIndices, List.length_take,length_sort]
        exact (min_le_right _ _).trans (card_le_univ _)
      have hg := (gauss_work (firstIndices r x) V).trans
        (Nat.mul_le_mul_right _ hl)
      refine Nat.add_le_add ?_ (ih (advance V r x))
      rw [mul_add (Fintype.card I), mul_comm (Fintype.card I) 5]
      exact Nat.add_le_add_right hg _
    · exact Nat.zero_le _

theorem reduction_correct (V : I → P → ℝ) {r : ℕ} (hr : RankAtMost V r)
    (n : ℕ) (x : I → ℝ) (hx : Box x) (hn : (fractional x).card ≤ n) :
    let y := (reduceOrdered V r n x).1
    Box y ∧ imageVec V y = imageVec V x ∧ (fractional y).card ≤ r ∧
      ∀ i, i ∉ fractional x → y i = x i := by
  induction n generalizing x with
  | zero => exact ⟨hx, rfl, hn.trans (Nat.zero_le _),fun _ _ => rfl⟩
  | succ n ih =>
    rw [reduceOrdered]
    split_ifs with hm
    · obtain ⟨hb,hv,hdec,hfix⟩ := advance_correct V hr x hx hm
      obtain ⟨hy,hyv,hyc,hkeep⟩ := ih _ hb (Nat.le_of_lt_succ (hdec.trans_le hn))
      refine ⟨hy,hyv.trans hv,hyc,?_⟩
      intro i hi
      have hni : i ∉ fractional (advance V r x) := by
        rw [mem_fractional, hfix i hi, ← mem_fractional]
        exact hi
      exact (hkeep i hni).trans (hfix i hi)
    · exact ⟨hx,rfl,le_of_not_gt hm,fun _ _ => rfl⟩

/-- Algorithm 1 and Lemma 3.1 for matrix rank, with at most |I| passes
and a polynomial bound on work in the scalar arithmetic model. -/
theorem ordered_matrix_reduction (V : Matrix I P ℝ) (x : I → ℝ) (hx : Box x) :
    let z := reduceOrdered V V.rank (Fintype.card I) x
    Box z.1 ∧ imageVec V z.1 = imageVec V x ∧ (fractional z.1).card ≤ V.rank ∧
    (∀ i, i ∉ fractional x → z.1 i = x i) ∧
    z.2 ≤ Fintype.card I * (Fintype.card I * (pivotWork (Fintype.card I) (Fintype.card P) + 5)) := by
  obtain ⟨hb,hv,hc,hfix⟩ := reduction_correct V (matrix_rank_bound V) _ x hx (card_le_univ _)
  exact ⟨hb,hv,hc,hfix,reduction_work V _ _ x⟩

def affineRound (V : Matrix I P ℝ) (a : P → ℝ) (x : I → ℝ) : I → ℝ :=
  let y := (reduceOrdered V V.rank (Fintype.card I) x).1
  (cachedComplete V a y).1

/-- Algorithm 3 takes a feasible η-optimal solution as its solver interface.
The returned column is the result of the two specified deterministic loops. -/
theorem affine_round_bound (V : Matrix I P ℝ) (a : P → ℝ) (x : I → ℝ)
    (hx : Box x) (R η : ℝ) (hc : ∀ i, energy (V i) ≤ R^2)
    (hqp : ∀ w, Box w → loss V a x ≤ loss V a w + η) :
    Binary (affineRound V a x) ∧
    ∀ w, Binary w → loss V a (affineRound V a x) ≤ loss V a w + (V.rank : ℝ)*R^2/4 + η := by
  let y := (reduceOrdered V V.rank (Fintype.card I) x).1
  obtain ⟨hb,hv,hcard,_,_⟩ := ordered_matrix_reduction V x hx
  obtain ⟨_,hz,_,_,hcost⟩ := cached_complete_correct V a y hb
  refine ⟨hz,?_⟩
  intro w hw
  have he : loss V a y = loss V a x := by unfold loss y; rw [hv]
  have hsum := row_cap V (fractional y) (sq_nonneg R) hcard (fun i _ => hc i)
  rw [he] at hcost
  change loss V a (cachedComplete V a y).1 ≤ _
  linarith [hqp w (binary_box hw)]

end Elimination

/-! ## Conditional head–tail certificate

The hypothesis on the projected second moment is the Loewner inequality
tested on every vector. The tail matrix can be any PSD form supported on the
projected subspace. Its Gram factor follows from positive semidefiniteness.
-/

def gramRows (R : J → I → ℝ) (i k : I) : ℝ := ∑ j, R j i * R j k

theorem gramRows_quad (R : J → I → ℝ) (e : I → ℝ) :
    quad (gramRows R) e = ∑ j, dot e (R j) ^ 2 := by
  simpa [quad,gramRows,gram,expect,dot,mul_comm] using
    (expect_square (fun _ : J => 1) R e).symm

theorem gramRows_trace (R : J → I → ℝ) :
    (∑ i, gramRows R i i) = ∑ j, energy (R j) := by
  unfold gramRows energy
  simp only [sq]
  exact sum_comm

theorem psd_gramRows (T : Matrix I I ℝ) (ht : T.PosSemidef) :
    ∃ R : I → I → ℝ, ∀ i k, T i k = gramRows R i k := by
  obtain ⟨R,hr⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp ht
  refine ⟨R,fun i k => ?_⟩
  rw [hr]
  simp [Matrix.mul_apply,gramRows]

theorem symmetric_dot (D : I → I → ℝ) (hs : ∀ i k, D i k = D k i) (x y : I → ℝ) :
    dot (imageVec D x) y = dot x (imageVec D y) := by
  unfold dot imageVec
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [hs i k]
  ring

theorem projection_bound (D : I → I → ℝ) (hs : ∀ i k, D i k = D k i)
    (hid : ∀ x, imageVec D (imageVec D x) = imageVec D x) (x : I → ℝ) :
    dot x (imageVec D x) ≤ energy x := by
  have he : energy (imageVec D x) = dot x (imageVec D x) := by
    simpa only [hid,energy,sq,dot] using symmetric_dot D hs x (imageVec D x)
  have hp : energy (fun i => x i - imageVec D x i) =
      energy x - 2*dot x (imageVec D x) + energy (imageVec D x) := by
    unfold energy dot
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith [energy_nonneg (fun i => x i - imageVec D x i)]

section Spectral
variable [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → I → ℝ)
variable (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ)
include hX

theorem integral_gramRows (R : J → I → ℝ) :
    (∫ ω, quad (gramRows R) (X ω) ∂μ) = ∑ j, quad (inputMoment μ X) (R j) := by
  simp_rw [gramRows_quad]
  exact integral_static μ X hX R

/-- The trace inequality of Appendix B.2. The projector is self-adjoint
and idempotent. Only support of the tail quadratic form is needed. -/
theorem projected_trace_bound (T : Matrix I I ℝ) (ht : T.PosSemidef)
    (D : I → I → ℝ) (hs : ∀ i k, D i k = D k i)
    (hid : ∀ x, imageVec D (imageVec D x) = imageVec D x)
    (hsupp : ∀ x, quad T x = quad T (imageVec D x)) (σ : ℝ)
    (hdom : ∀ x, quad (inputMoment μ X) (imageVec D x) ≤ σ^2 * dot x (imageVec D x)) :
    (∫ ω, quad T (X ω) ∂μ) ≤ σ^2 * T.trace := by
  obtain ⟨R,hR⟩ := psd_gramRows T ht
  have htrace : T.trace = ∑ j, energy (R j) := by
    rw [← gramRows_trace]
    exact sum_congr rfl fun i _ => hR i i
  have he (x : I → ℝ) : quad T x = quad (gramRows (fun j => imageVec D (R j))) x := by
    rw [hsupp x]
    have hh : quad T (imageVec D x) = quad (gramRows R) (imageVec D x) := by
      simp only [quad,hR]
    rw [hh,gramRows_quad,gramRows_quad]
    simp_rw [symmetric_dot D hs]
  simp_rw [he]
  rw [integral_gramRows μ X hX, htrace, Finset.mul_sum]
  exact sum_le_sum fun i _ => (hdom (R i)).trans
    (mul_le_mul_of_nonneg_left (projection_bound D hs hid (R i)) (sq_nonneg σ))

theorem quad_integrable (M : I → I → ℝ) : Integrable (fun ω => quad M (X ω)) μ := by
  unfold quad
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro k _
  have hi : MemLp (fun ω => X ω i * M i k) 2 μ := by
    simpa only [mul_comm] using (hX i).const_mul (M i k)
  exact hi.integrable_mul (hX k)

/-- Equations (22)–(24). J indexes the head coordinates. The two moment
hypotheses refer to the same random error, including when T is singular. -/
theorem spectral_certificate (M T : Matrix I I ℝ) (ht : T.PosSemidef)
    (Φ : J → I → ℝ) (hM : ∀ i k, M i k = gramRows Φ i k + T i k)
    (D : I → I → ℝ) (hs : ∀ i k, D i k = D k i)
    (hid : ∀ x, imageVec D (imageVec D x) = imageVec D x)
    (hsupp : ∀ x, quad T x = quad T (imageVec D x)) (Δ β σ : ℝ)
    (hh : ∀ j, (∫ ω, dot (X ω) (Φ j)^2 ∂μ) ≤ 10*Δ^2*β^2)
    (hdom : ∀ x, quad (inputMoment μ X) (imageVec D x) ≤ σ^2 * dot x (imageVec D x)) :
    (∫ ω, quad (gramRows Φ) (X ω) ∂μ) ≤ 10*Δ^2*(Fintype.card J : ℝ)*β^2 ∧
    (∫ ω, quad M (X ω) ∂μ) ≤ 10*Δ^2*(Fintype.card J : ℝ)*β^2 + σ^2*T.trace := by
  have hhead : (∫ ω, quad (gramRows Φ) (X ω) ∂μ) ≤ 10*Δ^2*(Fintype.card J : ℝ)*β^2 := by
    rw [integral_gramRows μ X hX]
    calc
      _ ≤ ∑ _j : J, 10*Δ^2*β^2 := sum_le_sum fun j _ => by
        rw [← integral_dot_sq μ X hX]
        exact hh j
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  have he (x : I → ℝ) : quad M x = quad (gramRows Φ) x + quad T x := by
    simp only [quad,hM,mul_add,add_mul,sum_add_distrib]
  refine ⟨hhead,?_⟩
  simp_rw [he]
  rw [integral_add (quad_integrable μ X hX _) (quad_integrable μ X hX _)]
  exact add_le_add hhead (projected_trace_bound μ X hX T ht D hs hid hsupp σ hdom)

end Spectral

/-! ## Rank-one PARTITION and the attainable-sum dynamic program -/

def columnBlock (v : I → ℝ) : Matrix I Unit ℝ := Matrix.of (fun i _ => v i)

theorem column_rank (v : I → ℝ) (hv : v ≠ 0) :
    (columnBlock v).rank = 1 ∧
    (columnBlock v * (columnBlock v).transpose).rank = 1 := by
  rw [Matrix.rank_self_mul_transpose,Matrix.rank_eq_finrank_span_cols]
  have he : Set.range (columnBlock v).col = {v} := by
    ext x
    exact ⟨fun ⟨_,hx⟩ => hx.symm,fun hx => ⟨(),(show x = v from hx).symm⟩⟩
  rw [he]
  exact ⟨finrank_span_singleton hv,finrank_span_singleton hv⟩

theorem column_objective (v e : I → ℝ) :
    loss (columnBlock v) 0 e = (∑ i, e i * v i)^2 ∧
    quad (columnBlock v * (columnBlock v).transpose) e = (∑ i, e i * v i)^2 := by
  constructor
  · simp [loss,energy,imageVec,columnBlock]
  · have he : columnBlock v * (columnBlock v).transpose =
        Matrix.of (fun i k => v i * v k) := by
      ext i k
      simp [Matrix.mul_apply,columnBlock]
    rw [he]
    exact outer_quad v e

/-- Distinct attainable sums and the number of shifted candidates generated.
Every transition retains both the exclude and include possibilities. -/
def sumDP (v : I → ℕ) : List I → Finset ℕ × ℕ
  | [] => ({0},0)
  | i::s =>
    let q := sumDP v s
    (q.1 ∪ q.1.image (fun a => v i + a), q.2 + q.1.card)

def selectedSum (v : I → ℕ) (s : Finset I) (b : I → Bool) : ℕ :=
  ∑ i ∈ s, if b i then v i else 0

section DP
variable [DecidableEq I]

omit [Fintype I] in
theorem selected_update (v : I → ℕ) (s : Finset I) (b : I → Bool)
    (i : I) (hi : i ∉ s) (t : Bool) :
    selectedSum v (insert i s) (Function.update b i t) =
      (if t then v i else 0) + selectedSum v s b := by
  unfold selectedSum
  rw [sum_insert hi, Function.update_self]
  congr 1
  apply sum_congr rfl
  intro k hk
  have he : k ≠ i := by rintro rfl; exact hi hk
  rw [Function.update_of_ne he]

omit [Fintype I] in
theorem attainable_iff (v : I → ℕ) (s : List I) (hs : s.Nodup) (m : ℕ) :
    m ∈ (sumDP v s).1 ↔ ∃ b, selectedSum v s.toFinset b = m := by
  induction s generalizing m with
  | nil =>
    simp [sumDP,selectedSum]
    exact eq_comm
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hs
    have hit : i ∉ s.toFinset := by simpa using hi
    simp only [sumDP,mem_union,mem_image,List.toFinset_cons]
    constructor
    · rintro (hm | ⟨k,hk,rfl⟩)
      · obtain ⟨b,hb⟩ := (ih hs _).mp hm
        exact ⟨Function.update b i false,by rw [selected_update v _ b i hit,hb]; simp⟩
      · obtain ⟨b,hb⟩ := (ih hs _).mp hk
        exact ⟨Function.update b i true,by rw [selected_update v _ b i hit,hb]; simp⟩
    · rintro ⟨b,rfl⟩
      have hm := (ih hs (selectedSum v s.toFinset b)).mpr ⟨b,rfl⟩
      have he : selectedSum v (insert i s.toFinset) b =
          (if b i then v i else 0) + selectedSum v s.toFinset b := sum_insert hit
      rw [he]
      cases b i
      · left; simpa using hm
      · exact Or.inr ⟨_,hm,rfl⟩

theorem dp_state_bound (v : I → ℕ) (s : List I) (hs : s.Nodup) :
    (sumDP v s).1.card ≤ (∑ i, v i) + 1 := by
  have hsub : (sumDP v s).1 ⊆ range ((∑ i, v i) + 1) := by
    intro k hk
    obtain ⟨b,rfl⟩ := (attainable_iff v s hs k).mp hk
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∑ i ∈ s.toFinset, v i := sum_le_sum fun i _ => by split_ifs <;> omega
      _ ≤ ∑ i, v i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  exact (card_le_card hsub).trans_eq (card_range _)

theorem dp_work_bound (v : I → ℕ) (s : List I) (hs : s.Nodup) :
    (sumDP v s).2 ≤ s.length * ((∑ i, v i) + 1) := by
  induction s with
  | nil => simp [sumDP]
  | cons i s ih =>
    have hn := (List.nodup_cons.mp hs).2
    rw [List.length_cons, Nat.succ_mul, sumDP]
    exact Nat.add_le_add (ih hn) (dp_state_bound v s hn)

/-- Equivalence of the executable finite-set test and the rank-one
zero-error question. The candidate count is pseudo-polynomial. -/
theorem partition_dp (v : I → ℕ) :
    let result := sumDP v univ.toList
    result.2 ≤ Fintype.card I * ((∑ i, v i) + 1) ∧
    ((∃ m ∈ result.1, 2*m = ∑ i, v i) ↔
      ∃ b : I → Bool, loss (columnBlock (fun i => (v i : ℝ))) 0
        (fun i => (if b i then (1:ℝ) else 0) - 1/2) = 0) := by
  intro result
  have hw := dp_work_bound v _ (nodup_toList univ)
  rw [length_toList,card_univ] at hw
  have he (b : I → Bool) :
      loss (columnBlock (fun i => (v i : ℝ))) 0
        (fun i => (if b i then (1:ℝ) else 0) - 1/2) = 0 ↔
      2*selectedSum v univ b = ∑ i, v i := by
    rw [(column_objective _ _).1,partition_iff]
    have h1 : (∑ i, if b i then (v i : ℝ) else 0) = ↑(selectedSum v univ b) := by
      simp [selectedSum, Nat.cast_ite]
    have h2 : (∑ i, if b i then (v i : ℝ) else 0) + (∑ i, if b i then (0:ℝ) else v i) =
        (↑(∑ i, v i) : ℝ) := by
      rw [← sum_add_distrib,Nat.cast_sum]
      exact sum_congr rfl fun i _ => by cases b i <;> simp
    rw [h1] at h2 ⊢
    have hh : 2*selectedSum v univ b = ∑ i, v i ↔
        2*(selectedSum v univ b : ℝ) = (↑(∑ i, v i) : ℝ) := by norm_cast
    rw [hh]
    constructor <;> intro h <;> linarith
  have hmem (m : ℕ) : m ∈ result.1 ↔ ∃ b, selectedSum v univ b = m := by
    simpa [result] using attainable_iff v _ (nodup_toList univ) m
  refine ⟨hw,?_⟩
  constructor
  · rintro ⟨m,hm,h⟩
    obtain ⟨b,rfl⟩ := (hmem m).mp hm
    exact ⟨b,(he b).mpr h⟩
  · rintro ⟨b,hb⟩
    exact ⟨_,(hmem _).mpr ⟨b,rfl⟩,(he b).mp hb⟩

end DP

/-! ## Verification of the two MAX-CUT reductions -/

section MaxCut
variable [DecidableEq I]

def edgeRows (u v : J → I) (j : J) (i : I) : ℝ :=
  (if i = u j then 1 else 0) + (if i = v j then 1 else 0)

def signless (u v : J → I) : Matrix I I ℝ := Matrix.of (gramRows (edgeRows u v))

def incidenceBlock (u v : J → I) : Matrix I J ℝ := Matrix.of (fun i j => edgeRows u v j i)

def cutSize (u v : J → I) (b : I → Bool) : ℕ :=
  (univ.filter fun j => b (u j) ≠ b (v j)).card

omit [Fintype I] [Fintype J] in
theorem incidence_binary (u v : J → I) (hloop : ∀ j, u j ≠ v j) (i : I) (j : J) :
    incidenceBlock u v i j = 0 ∨ incidenceBlock u v i j = 1 := by
  change edgeRows u v j i = 0 ∨ edgeRows u v j i = 1
  unfold edgeRows
  split_ifs with hu hv
  · exact False.elim (hloop j (hu.symm.trans hv))
  all_goals simp

omit [Fintype I] in
theorem signless_entry (u v : J → I) (hloop : ∀ j, u j ≠ v j) (i k : I) :
    ∃ n : ℕ, n ≤ Fintype.card J ∧ signless u v i k = (n : ℝ) := by
  let p := fun j => edgeRows u v j i = 1 ∧ edgeRows u v j k = 1
  refine ⟨(univ.filter p).card,card_le_univ _,?_⟩
  change (∑ j, edgeRows u v j i * edgeRows u v j k) = _
  rw [← sum_boole]
  apply sum_congr rfl
  intro j _
  have hi : edgeRows u v j i = 0 ∨ edgeRows u v j i = 1 := incidence_binary u v hloop i j
  have hk : edgeRows u v j k = 0 ∨ edgeRows u v j k = 1 := incidence_binary u v hloop k j
  rcases hi with hi|hi <;> rcases hk with hk|hk <;> simp [p,hi,hk]

theorem signless_psd (u v : J → I) : (signless u v).PosSemidef := by
  let H := Matrix.of (edgeRows u v)
  have he : signless u v = H.conjTranspose * H := by
    ext i k
    simp [signless, H, gramRows, Matrix.mul_apply]
  rw [he]
  exact Matrix.posSemidef_conjTranspose_mul_self H

theorem incidence_dynamic (u v : J → I) (e : I → ℝ) :
    loss (incidenceBlock u v) 0 e = quad (signless u v) e := by
  change loss _ _ e = quad (gramRows (edgeRows u v)) e
  rw [gramRows_quad]
  simp [loss,energy,imageVec,incidenceBlock,dot]

/-- The static and dynamic tests are equivalent to the same cut certificate.
The threshold uses subtraction in ℝ, so C can even exceed the edge count. -/
theorem maxcut_tests (u v : J → I) (b : I → Bool) (C : ℕ) :
    let e := fun i => signError (b i)
    let t := (Fintype.card J : ℝ) - C
    (quad (signless u v) e ≤ t ↔ C ≤ cutSize u v b) ∧
    (loss (incidenceBlock u v) 0 e ≤ t ↔ C ≤ cutSize u v b) := by
  intro e t
  rw [incidence_dynamic]
  have he : quad (signless u v) e = (Fintype.card J : ℝ) - cutSize u v b := by
    change quad (gramRows (edgeRows u v)) e = _
    rw [gramRows_quad,cutSize,← sum_boole,← cut_identity]
    apply sum_congr rfl
    intro j _
    simp [dot,edgeRows,mul_add,sum_add_distrib,e]
  unfold t
  rw [he,sub_le_sub_iff_left]
  simp

omit [Fintype I] in
theorem incidence_calibration (u v : J → I) (i k : I) :
    gram (fun _ : J => 1/(Fintype.card J : ℝ)) (edgeRows u v) i k =
      signless u v i k / (Fintype.card J : ℝ) := by
  change (∑ j, 1/(Fintype.card J : ℝ)*(edgeRows u v j i * edgeRows u v j k)) =
    (∑ j, edgeRows u v j i * edgeRows u v j k)/(Fintype.card J : ℝ)
  rw [← Finset.mul_sum]
  ring

end MaxCut

/-- Corollary 3.5, the number of distinct binary branches. -/
theorem heavy_branch_count [DecidableEq I] (V : I → P → ℝ) (ε : ℝ) (r : ℕ)
    (he : 0 < ε) (hr : 0 < (r : ℝ)) (hv : 0 < total V) :
    Fintype.card (heavy V (ε * total V / (3*r)) → Bool) ≤ 2 ^ ⌈3*(r : ℝ)/ε⌉₊ := by
  classical
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  apply Nat.pow_le_pow_right (by decide)
  have h := (heavy_card V ε r he hr hv).le.trans (Nat.le_ceil _)
  exact_mod_cast h

/-! ## From the directional walk theorem to a simultaneous guarantee

We work in orthonormal row-span coordinates. The external walk estimate is
given on the normalized signed discrepancy 2Z/R. A half-net may contain
points on the whole sphere, so its positive sides alone suffice.
-/

def HalfNet (d : J → I → ℝ) : Prop :=
  ∀ x, energy x = 1 → ∃ j, energy (fun i => x i - d j i) ≤ 1/4

omit [Fintype J] in
theorem net_witness (d : J → I → ℝ) (hn : HalfNet d) (z : I → ℝ)
    (hz : 0 < Real.sqrt (energy z)) : ∃ j, Real.sqrt (energy z) ≤ 2 * dot z (d j) := by
  let n := Real.sqrt (energy z)
  have hn2 : n^2 = energy z := Real.sq_sqrt (energy_nonneg z)
  have hnz : n ≠ 0 := hz.ne'
  let x := fun i => z i / n
  have hux : energy x = 1 := by
    unfold energy x
    simp only [div_pow, ← Finset.sum_div]
    change energy z / n^2 = 1
    rw [← hn2, div_self (pow_ne_zero _ hnz)]
  obtain ⟨j,hj⟩ := hn x hux
  let y := fun i => x i - d j i
  have hcs : dot z y ^ 2 ≤ energy z * energy y :=
    Finset.sum_mul_sq_le_sq_mul_sq univ z y
  have hsq : dot z y ^ 2 ≤ energy z * (1/4) :=
    hcs.trans (mul_le_mul_of_nonneg_left hj (energy_nonneg _))
  have hdot : dot z x = n := by
    unfold dot x
    simp only [← mul_div_assoc,← Finset.sum_div,← sq]
    change energy z / n = n
    rw [← hn2, sq, mul_div_cancel_right₀ _ hnz]
  have hy : dot z y = n - dot z (d j) := by
    rw [← hdot]
    simp [dot,y,mul_sub,sum_sub_distrib]
  have hb : dot z y ≤ n/2 := by
    by_contra! h
    have ht := mul_self_lt_mul_self (show 0 ≤ n/2 by exact div_nonneg hz.le (by norm_num)) h
    nlinarith
  exact ⟨j,show n ≤ 2 * dot z (d j) by linarith⟩

theorem threshold_mass (r : ℕ) (δ : ℝ) (hδ : 0 < δ) (hu : δ < 1) :
    let t := 2 * Real.sqrt 20 * Real.sqrt (r * Real.log 5 + Real.log (2/δ))
    (5:ℝ)^r * Real.exp (-t^2 / 80) = δ/2 := by
  intro t
  have h1 : 1 ≤ 2/δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hp : 0 ≤ (r:ℝ)*Real.log 5 + Real.log (2/δ) :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
      (Real.log_nonneg h1)
  have he : -t^2 / 80 = -((r:ℝ)*Real.log 5 + Real.log (2/δ)) := by
    unfold t
    rw [mul_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 20)]
    ring
  rw [he,Real.exp_neg,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 5),
    Real.exp_log (by linarith : 0 < 2/δ)]
  field_simp
  ring

section Walk
variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Equation (20) from a half-net of size at most 5ʳ and the normalized
directional MGF estimate. No independence between projections is assumed. -/
theorem walk_net_tail (Z : Ω → I → ℝ) (d : J → I → ℝ) (hn : HalfNet d)
    (hc : Fintype.card J ≤ 5 ^ Fintype.card I) (R δ : ℝ)
    (hR : 0 < R) (hδ : 0 < δ) (hu : δ < 1)
    (hwalk : ∀ j, HasSubgaussianMGF (fun ω => 2*dot (Z ω) (d j)/R) 40 μ) :
    1 - δ ≤ μ.real {ω | Real.sqrt (energy (Z ω)) ≤
      2 * Real.sqrt 20 * R * Real.sqrt ((Fintype.card I : ℝ)*Real.log 5 + Real.log (2/δ))} := by
  let r := Fintype.card I
  let t := 2 * Real.sqrt 20 * Real.sqrt ((r:ℝ) * Real.log 5 + Real.log (2/δ))
  have ht : 0 ≤ t := by unfold t; positivity
  let bad := fun j => {ω | t ≤ 2*dot (Z ω) (d j)/R}
  have htail (j : J) : μ.real (bad j) ≤ Real.exp (-t^2/80) := by
    have h := (hwalk j).measure_ge_le ht
    norm_num at h
    exact h
  have hbound : μ.real (⋃ j, bad j) ≤ δ/2 := by
    calc
      _ ≤ ∑ j, μ.real (bad j) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _j : J, Real.exp (-t^2/80) := sum_le_sum fun j _ => htail j
      _ = (Fintype.card J : ℝ) * Real.exp (-t^2/80) := by simp
      _ ≤ (5:ℝ)^r * Real.exp (-t^2/80) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast hc) (Real.exp_pos _).le
      _ = δ/2 := threshold_mass r δ hδ hu
  let good := {ω | Real.sqrt (energy (Z ω)) ≤ t * R}
  have cover : good ∪ (⋃ j, bad j) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    by_cases hg : Real.sqrt (energy (Z ω)) ≤ t * R
    · exact Or.inl hg
    · have hz := lt_of_not_ge hg
      obtain ⟨j,hj⟩ := net_witness d hn (Z ω) ((mul_nonneg ht hR.le).trans_lt hz)
      exact Or.inr (Set.mem_iUnion.mpr ⟨j,(le_div_iff₀ hR).mpr (hz.le.trans hj)⟩)
  have hp := measureReal_union_le (μ := μ) good (⋃ j, bad j)
  rw [cover,measureReal_univ_eq_one] at hp
  have he : 2 * Real.sqrt 20 * R * Real.sqrt ((Fintype.card I : ℝ)*Real.log 5 + Real.log (2/δ))
      = t*R := by unfold t r; ring
  rw [he]
  change 1 - δ ≤ μ.real good
  linarith

/-- Equation (21) and the affine fixed-offset conclusion on arbitrary
probability spaces, from the directional second moments in the same basis. -/
theorem walk_affine_bound (Z : Ω → I → ℝ) (g : I → ℝ) (R : ℝ)
    (hZ : ∀ i, MemLp (fun ω => Z ω i) 2 μ)
    (hm : ∀ i, (∫ ω, Z ω i ∂μ) = 0)
    (hs : ∀ i, (∫ ω, Z ω i ^ 2 ∂μ) ≤ 10 * R^2) :
    (∫ ω, energy (fun i => Z ω i + g i) ∂μ) ≤
      energy g + 10*R^2*(Fintype.card I : ℝ) := by
  have hi (i : I) : Integrable (fun ω => (Z ω i + g i)^2) μ :=
    ((hZ i).add (memLp_const (g i))).integrable_sq
  have he (i : I) : (∫ ω, (Z ω i + g i)^2 ∂μ) ≤ g i ^ 2 + 10*R^2 := by
    have ha : (fun ω => (Z ω i + g i)^2) =
        (fun ω => Z ω i ^ 2 + (2*g i)*Z ω i + g i ^ 2) := by funext ω; ring
    have ht := ((hZ i).integrable (by norm_num)).const_mul (2*g i)
    have hu : Integrable (fun ω => Z ω i ^ 2 + (2*g i)*Z ω i) μ := (hZ i).integrable_sq.add ht
    rw [ha,integral_add hu (integrable_const _), integral_add (hZ i).integrable_sq ht,
      integral_const_mul, hm, integral_const,measureReal_univ_eq_one,one_smul]
    linarith [hs i]
  unfold energy
  rw [integral_finset_sum _ (fun i _ => hi i)]
  calc
    _ ≤ ∑ i, (g i ^ 2 + 10*R^2) := sum_le_sum fun i _ => he i
    _ = _ := by rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]; ring

end Walk

/-! ## Complete pipeline and enumeration of prescribed heavy bits -/

section Pipeline
variable [LinearOrder I] [LinearOrder P]

/-- An exact compact-box solver as a mathematical selector. -/
def relaxedStart (V : Matrix I P ℝ) (a : P → ℝ) : I → ℝ := (relaxed_minimum V a).choose

theorem exact_affine_round (V : Matrix I P ℝ) (a : P → ℝ) (R : ℝ)
    (hc : ∀ i, energy (V i) ≤ R^2) :
    let z := affineRound V a (relaxedStart V a)
    Binary z ∧ ∀ w, Binary w → loss V a z ≤ loss V a w + (V.rank : ℝ)*R^2/4 := by
  have hs := (relaxed_minimum V a).choose_spec
  simpa [relaxedStart] using affine_round_bound V a _ hs.1 R 0 hc
    (fun w hw => by simpa using hs.2 w hw)

/-- Algorithm 3 on a heavy face. The bound uses only light rows. -/
theorem ordered_face_round (V : Matrix I P ℝ) (a : P → ℝ) (τ η : ℝ)
    (ht : 0 ≤ τ) (b : heavy V τ → Bool) (x : I → ℝ) (hx : Box x)
    (hb : Matches (heavy V τ) b x)
    (hqp : ∀ w, Box w → Matches (heavy V τ) b w → loss V a x ≤ loss V a w + η) :
    let z := affineRound V a x
    Binary z ∧ Matches (heavy V τ) b z ∧
    ∀ w, Binary w → Matches (heavy V τ) b w →
      loss V a z ≤ loss V a w + (V.rank : ℝ)*τ/4 + η := by
  let y := (reduceOrdered V V.rank (Fintype.card I) x).1
  obtain ⟨hy,hv,hcard,hfixed,_⟩ := ordered_matrix_reduction V x hx
  obtain ⟨_,hz,hkeep,_,hcost⟩ := cached_complete_correct V a y hy
  have hi (i : I) (him : i ∈ heavy V τ) : i ∉ fractional x := by
    rw [mem_fractional,hb ⟨i,him⟩]
    split_ifs <;> norm_num
  have hi' (i : I) (him : i ∈ heavy V τ) : i ∉ fractional y := by
    have he : y i = x i := hfixed i (hi i him)
    rw [mem_fractional, he, ← mem_fractional]
    exact hi i him
  have hc (i : I) (hi : i ∈ fractional y) : energy (V i) ≤ τ := by
    by_contra hn
    exact hi' i (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hn⟩) hi
  refine ⟨hz,?_,?_⟩
  · intro i
    exact (hkeep i.val (hi' i.val i.property)).trans
      ((hfixed i.val (hi i.val i.property)).trans (hb i))
  · intro w hw hmatch
    have he : loss V a y = loss V a x := by unfold loss y; rw [hv]
    rw [he] at hcost
    change loss V a (cachedComplete V a y).1 ≤ _
    linarith [row_cap V (fractional y) ht hcard hc,hqp w (binary_box hw) hmatch]

/-- The candidate at a branch is fully specified by its starting point.
Select a minimizer of the resulting finite table. -/
def enumerateRounded (V : Matrix I P ℝ) (a : P → ℝ) (H : Finset I)
    (start : (H → Bool) → I → ℝ) : I → ℝ :=
  let b := (exists_min_image univ (fun b => loss V a (affineRound V a (start b))) univ_nonempty).choose
  affineRound V a (start b)

theorem enumeration_correct (V : Matrix I P ℝ) (a : P → ℝ) (ε η : ℝ)
    (he : 0 < ε) (hr : 0 < (V.rank : ℝ)) (hv : 0 < total V)
    (τ : ℝ) (ht : τ = ε * total V / (3 * V.rank))
    (start : (heavy V τ → Bool) → I → ℝ)
    (hx : ∀ b, Box (start b)) (hb : ∀ b, Matches (heavy V τ) b (start b))
    (hqp : ∀ b w, Box w → Matches (heavy V τ) b w →
      loss V a (start b) ≤ loss V a w + η) :
    let z := enumerateRounded V a (heavy V τ) start
    Fintype.card (heavy V τ → Bool) ≤ 2 ^ ⌈3*(V.rank : ℝ)/ε⌉₊ ∧
    Binary z ∧ ∀ w, Binary w → loss V a z ≤ loss V a w + ε*(total V/12) + η := by
  have hpos : 0 ≤ τ := by
    rw [ht]
    exact (div_pos (mul_pos he hv) (by linarith)).le
  have hp (b : heavy V τ → Bool) :=
    ordered_face_round V a τ η hpos b (start b) (hx b) (hb b) (hqp b)
  have hmin := (exists_min_image univ (fun b => loss V a (affineRound V a (start b)))
    univ_nonempty).choose_spec.2
  refine ⟨?_,(hp _).1,?_⟩
  · rw [ht]
    exact heavy_branch_count V ε V.rank he hr hv
  · intro w hw
    let c := fun i : heavy V τ => decide (w i.val = 1)
    have hm : Matches (heavy V τ) c w := by
      intro i
      rcases hw i.val with hh | hh <;> simp [c,hh]
    have h := (hmin c (mem_univ c)).trans ((hp c).2.2 w hw hm)
    have hpen : (V.rank : ℝ)*τ/4 = ε*(total V/12) := by rw [ht,heavy_penalty _ _ _ hr]
    rw [hpen] at h
    exact h

end Pipeline
end Atlas.Discrepancy
