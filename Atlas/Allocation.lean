import Atlas.Preconditioning
import Atlas.Supplement
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Continuous allocation, companders and clipping. -/
noncomputable section
namespace Atlas.Preconditioning
open Finset Real MeasureTheory
variable {I : Type*} [Fintype I]

/-- Index both operands by their disjoint union. Put cross weights on directed
A-to-B edges and zero elsewhere. Each edge is then counted once. -/
def storageLoss (p x : I → ℝ) (w : I → I → ℝ) : ℝ :=
  (∑ i, p i * rate (x i)) + ∑ i, ∑ j, w i j * rate (x i + x j)

def waterLevel (p x : I → ℝ) (w : I → I → ℝ) (i : I) : ℝ :=
  2 * log 2 * (p i * rate (x i) + ∑ j, (w i j + w j i) * rate (x i + x j))

theorem rate_derivative (x d : ℝ) :
    HasDerivAt (fun t : ℝ => rate (x + t*d)) (-2 * log 2 * rate x * d) 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).mul_const d).const_add x).const_mul (-2 * log 2)
  convert h.exp using 1
  simp only [zero_mul, add_zero, one_mul, rate]
  ring

theorem allocation_derivative (p x d : I → ℝ) (w : I → I → ℝ) :
    HasDerivAt (fun t : ℝ => storageLoss p (fun i => x i + t*d i) w)
      (-(∑ i, waterLevel p x w i * d i)) 0 := by
  have h1 := HasDerivAt.sum (u := univ) (fun i _ => (rate_derivative (x i) (d i)).const_mul (p i))
  have h2 := HasDerivAt.sum (u := univ) (fun i _ =>
    HasDerivAt.sum (u := univ) (fun j _ =>
      (rate_derivative (x i + x j) (d i + d j)).const_mul (w i j)))
  convert h1.add h2 using 1
  · funext t
    unfold storageLoss
    refine congrArg (fun q : ℝ => (∑ i, p i * rate (x i + t*d i)) + q) ?_
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    apply congrArg (fun z => w i j * rate z)
    ring
  · unfold waterLevel
    simp only [mul_add, add_mul, sum_add_distrib, mul_sum, sum_mul, neg_add, ← sum_neg_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact sum_congr rfl fun i _ => by ring
    refine congrArg₂ (· + ·) ?_ ?_
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [add_comm (x j)]; ring

/-- Interior optimality along all storage-preserving lines implies one common
multiplier. No convexity or positivity of the cross weights is needed. -/
theorem water_filling [Nonempty I] (p x n : I → ℝ) (w : I → I → ℝ)
    (hn : ∀ i, 0 < n i)
    (h : ∀ d : I → ℝ, (∑ i, n i * d i) = 0 →
      IsLocalMin (fun t : ℝ => storageLoss p (fun i => x i + t*d i) w) 0) :
    ∃ L : ℝ, ∀ i, waterLevel p x w i = L * n i := by
  classical
  obtain ⟨j⟩ := ‹Nonempty I›
  refine ⟨waterLevel p x w j / n j, fun i => ?_⟩
  let d : I → ℝ := fun k => (if k = i then n j else 0) - (if k = j then n i else 0)
  have ds (a : I → ℝ) : ∑ k, a k * d k = a i * n j - a j * n i := by
    simp [d, mul_sub, sum_sub_distrib, mul_ite]
  have e := (h d (by rw [ds, mul_comm, sub_self])).hasDerivAt_eq_zero
    (allocation_derivative p x d w)
  rw [ds, neg_eq_zero, sub_eq_zero] at e
  rw [div_mul_eq_mul_div, eq_div_iff (hn j).ne']
  exact e

/-- Supporting plane for the companding integrand. Zero density is permitted
only where the weighted source vanishes. -/
theorem density_bound (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : v = 0 → u = 0) :
    3*u - 2*v ≤ u^3/v^2 := by
  rcases hv.eq_or_lt with he|he
  · simp [h he.symm, ← he]
  rw [le_div_iff₀ (sq_pos_of_pos he)]
  nlinarith [mul_nonneg (sq_nonneg (u-v)) (show 0 ≤ u + 2*v by positivity)]

/-- Equations (43)–(44). z is the nonnegative cube root of the weighted
density fω. The measure may be restricted to the support. -/
theorem compander {X : Type*} [MeasurableSpace X] (μ : Measure X) (f ω z l : X → ℝ)
    (K Z : ℝ) (hK : 0 < K) (hZ : 0 < Z)
    (hz : ∀ᵐ x ∂μ, 0 ≤ z x ∧ z x ^ 3 = f x * ω x)
    (hl : ∀ᵐ x ∂μ, 0 ≤ l x ∧ (l x = 0 → z x = 0))
    (iz : Integrable z μ) (il : Integrable l μ)
    (ic : Integrable (fun x => f x * ω x / l x ^ 2) μ)
    (nz : (∫ x, z x ∂μ) = Z) (nl : (∫ x, l x ∂μ) = 1) :
    (∫ x, z x / Z ∂μ) = 1 ∧
    (∫ x, f x * ω x / (z x / Z)^2 ∂μ) / (12*K^2) = Z^3 / (12*K^2) ∧
    Z^3 / (12*K^2) ≤ (∫ x, f x * ω x / l x^2 ∂μ) / (12*K^2) := by
  refine ⟨by rw [integral_div, nz, div_self hZ.ne'], ?_, ?_⟩
  · have e : (∫ x, f x * ω x / (z x / Z)^2 ∂μ) = ∫ x, Z^2*z x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hz] with x hx
      rw [← hx.2]
      by_cases h : z x = 0
      · simp [h]
      field_simp; ring
    rw [e, integral_const_mul, nz]
    ring
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have h := integral_mono_ae ((iz.const_mul (3*Z^2)).sub (il.const_mul (2*Z^3))) ic (by
      filter_upwards [hz, hl] with x hx hy
      dsimp
      rw [← hx.2]
      have a := density_bound (z x) (Z*l x) hx.1 (mul_nonneg hZ.le hy.1)
        (fun hv => hy.2 ((mul_eq_zero.mp hv).resolve_left hZ.ne'))
      have b := mul_le_mul_of_nonneg_left a (sq_nonneg Z)
      rw [mul_pow, mul_comm (Z^2) (l x^2), ← div_div, mul_div_cancel₀ _ (pow_ne_zero 2 hZ.ne')] at b
      linarith)
    simp only [Pi.sub_apply] at h
    rw [integral_sub (iz.const_mul _) (il.const_mul _), integral_const_mul, integral_const_mul,
      nz, nl] at h
    linarith

theorem nearest_assignment (w z a b : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, |z i - a i| ≤ |z i - b i|) :
    ∑ i, w i * (z i - a i)^2 ≤ ∑ i, w i * (z i - b i)^2 :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sq_le_sq.mpr (h i)) (hw i)

theorem lloyd_centroid (w z : I → ℝ) (h : 0 < ∑ i, w i) (t : ℝ) :
    let c := (∑ i, w i * z i) / ∑ i, w i
    ∑ i, w i * (z i - c) = 0 ∧
    (∑ i, w i * (z i - t)^2) =
      (∑ i, w i * (z i - c)^2) + (∑ i, w i) * (t-c)^2 ∧
    (∑ i, w i * (z i - c)^2) ≤ ∑ i, w i * (z i - t)^2 := by
  intro c
  have e : ∑ i, w i * (z i - c) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, c, mul_div_cancel₀ _ h.ne', sub_self]
  have q : (∑ i, w i * (z i - t)^2) =
      (∑ i, w i * (z i - c)^2) + (∑ i, w i) * (t-c)^2 := by
    calc
      _ = (∑ i, w i * (z i - c)^2) + (∑ i, w i) * (t-c)^2 -
          2*(t-c)*(∑ i, w i * (z i - c)) := by
            rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
            exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [e, mul_zero, sub_zero]
  exact ⟨e, q, q.symm ▸ le_add_of_nonneg_right (mul_nonneg h.le (sq_nonneg _))⟩
end Atlas.Preconditioning
