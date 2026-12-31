import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Probability.Integration
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The diagnostic in (39) and the infinite-series error in (40).
Residues are measured in multiples of the quantizer step. Index n refers to harmonic n+1. -/
noncomputable section
namespace Atlas.Preconditioning
open Finset MeasureTheory
open scoped ComplexConjugate

def phase (n : ℕ) (x : ℝ) :=
  Complex.exp (((n+1 : ℕ) : ℂ) * (2*Real.pi*Complex.I) * x)

theorem phase_continuous (n : ℕ) : Continuous (phase n) := by
  unfold phase
  fun_prop

theorem phase_unit (n : ℕ) (x : ℝ) : ‖phase n x‖ = 1 := by
  simp [phase,Complex.norm_exp]

theorem phase_integral (n : ℕ) : (∫ x in (0:ℝ)..1, phase n x) = 0 := by
  have h : ((n+1:ℕ) : ℂ) * (2*Real.pi*Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  unfold phase
  rw [integral_exp_mul_complex h, Complex.ofReal_one, mul_one, Complex.exp_nat_mul_two_pi_mul_I]
  simp

variable {I : Type*} [Fintype I] [Nonempty I]

def harmonic (x : I → ℝ) (n : ℕ) : ℝ :=
  (‖∑ i, phase n (x i)‖ ^ 2 / (Fintype.card I : ℝ)^2) / ((n:ℝ)+1)^2

theorem harmonic_bound (x : I → ℝ) (n : ℕ) :
    0 ≤ harmonic x n ∧ harmonic x n ≤ 1 / ((n:ℝ)+1)^2 := by
  unfold harmonic
  refine ⟨by positivity, div_le_div_of_nonneg_right ?_ (by positivity)⟩
  have hn : ‖∑ i, phase n (x i)‖ ≤ (Fintype.card I:ℝ) := by
    exact (norm_sum_le _ _).trans_eq (by simp [phase_unit])
  exact (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (norm_nonneg _) hn _)

theorem harmonic_remainder (x : I → ℝ) (L : ℕ) (hp : 0 < L) (m : ℕ) :
    ∑ i ∈ range m, harmonic x (i+L) ≤ 1/(L:ℝ) := by
  let f := fun i : ℕ => 1 / ((i:ℝ) + L)
  calc
    _ ≤ ∑ i ∈ range m, (f i - f (i+1)) := by
      refine sum_le_sum fun i _ => (harmonic_bound _ _).2.trans ?_
      dsimp [f]
      push_cast
      rw [add_right_comm (i:ℝ) 1 (L:ℝ)]
      have h : 0 < (i:ℝ) + L := by positivity
      field_simp
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    _ ≤ _ := by
      rw [sum_range_sub']
      dsimp [f]
      rw [Nat.cast_zero, zero_add]
      exact sub_le_self _ (by positivity)

theorem diagnostic_tail (x : I → ℝ) (L : ℕ) (hp : 0 < L) :
    Summable (harmonic x) ∧
    0 ≤ (∑' n, harmonic x n) - (∑ i ∈ range L, harmonic x i) ∧
    (∑' n, harmonic x n) - (∑ i ∈ range L, harmonic x i) ≤ 1/(L:ℝ) := by
  have nn : ∀ i, 0 ≤ harmonic x (i+L) := fun _ => (harmonic_bound _ _).1
  have hs := summable_of_sum_range_le nn (harmonic_remainder x L hp)
  have h := (summable_nat_add_iff L).mp hs
  rw [← h.sum_add_tsum_nat_add L, add_sub_cancel_left]
  exact ⟨h,tsum_nonneg nn,hs.tsum_le_of_sum_range_le (harmonic_remainder x L hp)⟩

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Pairwise product-uniform law on the unit interval in continuous-test form.
Pairwise independence suffices. No joint independence beyond pairs is used. -/
def residuePairs (X : I → Ω → ℝ) :=
  ∀ i j, i ≠ j → ∀ F : ℝ → ℝ → ℂ, Continuous (Function.uncurry F) →
    (∫ w, F (X i w) (X j w) ∂μ) = ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, F x y

omit [Fintype I] [Nonempty I] in
theorem phase_cross (X : I → Ω → ℝ) (h : residuePairs μ X) (n : ℕ) (i j : I)
    [DecidableEq I] :
    (∫ w, phase n (X i w) * conj (phase n (X j w)) ∂μ) = if i = j then 1 else 0 := by
  by_cases e : i = j
  · subst j
    simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_unit]
  rw [if_neg e, h i j e (fun x y => phase n x * conj (phase n y))
    ((phase_continuous n |>.comp continuous_fst).mul
      (Complex.continuous_conj.comp ((phase_continuous n).comp continuous_snd)))]
  simp only [intervalIntegral.integral_mul_const, phase_integral, zero_mul, intervalIntegral.integral_zero]

omit [Nonempty I] in
theorem phase_second_moment (X : I → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (h : residuePairs μ X) (n : ℕ) :
    (∫ w, ‖∑ i, phase n (X i w)‖^2 ∂μ) = Fintype.card I := by
  classical
  have hi (i j : I) : Integrable (fun w => phase n (X i w) * conj (phase n (X j w))) μ := by
    apply (integrable_const (1:ℝ)).mono'
    · exact (((phase_continuous n).measurable.comp (hm i)).mul
        (Complex.continuous_conj.measurable.comp ((phase_continuous n).measurable.comp (hm j)))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun w => by simp [norm_mul,phase_unit]
  apply Complex.ofReal_inj.mp
  rw [← integral_complex_ofReal]
  simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul, mul_sum]
  rw [integral_finset_sum univ (fun j _ => integrable_finset_sum univ (fun i _ => hi i j))]
  have q (j : I) := integral_finset_sum univ (fun i _ => hi i j)
  simp_rw [q, phase_cross μ X h]
  simp

theorem diagnostic_null (X : I → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (h : residuePairs μ X) (L : ℕ) :
    (∫ w, ∑ n ∈ range L, harmonic (fun i => X i w) n ∂μ) =
      (∑ n ∈ range L, 1 / ((n:ℝ)+1)^2) / Fintype.card I := by
  have hi (n : ℕ) : Integrable (fun w => harmonic (fun i => X i w) n) μ := by
    apply (integrable_const (1 / ((n:ℝ)+1)^2)).mono'
    · unfold harmonic
      have m (i : I) := (phase_continuous n).measurable.comp (hm i)
      have mm : Measurable (fun w => ∑ i, phase n (X i w)) :=
        Finset.measurable_sum _ fun i _ => m i
      exact (((mm.norm.pow_const _).div_const _).div_const _).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (harmonic_bound _ _).1]
        exact (harmonic_bound _ _).2
  rw [integral_finset_sum _ (fun n _ => hi n), sum_div]
  refine sum_congr rfl fun n _ => ?_
  unfold harmonic
  rw [integral_div, integral_div, phase_second_moment μ X hm h]
  have hn : 0 < (Fintype.card I : ℝ) := by positivity
  field_simp
  ring

end Atlas.Preconditioning
