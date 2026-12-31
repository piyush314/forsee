import Atlas.Preconditioning
import Mathlib.Topology.Order.IntermediateValue

/-! Refinement of variance fields, tight epigraphs, and the clipping surrogate. -/
noncomputable section
namespace Atlas.Preconditioning
open Finset Real
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def hingeCost (w z : I → ℝ) (q t : ℝ) :=
  q*t^2 + ∑ i, w i * max (|z i|-t) 0 ^ 2

def overload (w z : I → ℝ) (t : ℝ) :=
  ∑ i, w i * max (|z i|-t) 0

theorem hinge_support (a x y : ℝ) :
    max (a-x) 0 ^ 2 - 2*max (a-x) 0 * (y-x) ≤ max (a-y) 0 ^ 2 := by
  rcases le_total (a-x) 0 with h|h
  · rw [max_eq_right h]
    simp [sq_nonneg]
  rw [max_eq_left h]
  nlinarith [sq_nonneg (max (a-y) 0 - (a-x)), mul_le_mul_of_nonneg_left
    (le_max_left (a-y) 0) h]

theorem clip_support (w z : I → ℝ) (hw : ∀ i, 0 ≤ w i) (q x y : ℝ) :
    hingeCost w z q x + 2*(q*x - overload w z x)*(y-x) + q*(y-x)^2 ≤
    hingeCost w z q y := by
  have h : (∑ i, w i * max (|z i|-x) 0 ^ 2) - (∑ i, w i * max (|z i|-x) 0) * (2*(y-x)) ≤
      ∑ i, w i * max (|z i|-y) 0 ^ 2 := by
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (hinge_support |z i| x y) (hw i)]
  unfold hingeCost overload
  linarith only [h]

theorem clip_convex (w z : I → ℝ) (hw : ∀ i, 0 ≤ w i) (q : ℝ) (hq : 0 ≤ q) :
    ConvexOn ℝ Set.univ (hingeCost w z q) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  let t := a*x + b*y
  let s := 2*(q*t - overload w z t)
  have aux (r : ℝ) : hingeCost w z q t + s*(r-t) ≤ hingeCost w z q r := by
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hq (sq_nonneg _))) (clip_support w z hw q t r)
  calc
    _ = a*(hingeCost w z q t + s*(x-t)) + b*(hingeCost w z q t + s*(y-t)) := by
      have e : a*x + b*y = t := rfl
      change hingeCost w z q t = _
      linear_combination (s*t - hingeCost w z q t) * hab - s * e
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (aux x) ha) (mul_le_mul_of_nonneg_left (aux y) hb)

/-- Take q = c times total weight. The root is allowed to be zero if the
weighted data vanish. The inequality certifies uniqueness of the minimizer. -/
theorem optimal_threshold (w z : I → ℝ) (hw : ∀ i, 0 ≤ w i) (q : ℝ) (hq : 0 < q) :
    ∃ x : ℝ, 0 ≤ x ∧ q*x = overload w z x ∧
      (∀ y, q*y = overload w z y → y = x) ∧
      ∀ y, y ≠ x → hingeCost w z q x < hingeCost w z q y := by
  let b := overload w z 0 / q
  have nn : 0 ≤ overload w z 0 := sum_nonneg fun i _ =>
    mul_nonneg (hw i) (le_max_right _ _)
  have hb : 0 ≤ b := div_nonneg nn hq.le
  have hb' : overload w z b ≤ q*b := by
    rw [show q*b = overload w z 0 from mul_div_cancel₀ _ hq.ne']
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (max_le_max (sub_le_sub_left hb _) le_rfl) (hw i)
  have cont : Continuous (fun t => q*t - overload w z t) := by
    unfold overload
    exact (continuous_const.mul continuous_id).sub (continuous_finset_sum _ fun i _ =>
      continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const))
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hb cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (q*0 - overload w z 0) (q*b - overload w z b) from
      ⟨by linarith, sub_nonneg.mpr hb'⟩)
  have strict (t y : ℝ) (ht : q*t = overload w z t) (hne : y ≠ t) :
      hingeCost w z q t < hingeCost w z q y := by
    have h := clip_support w z hw q t y
    rw [ht, sub_self, mul_zero, zero_mul, add_zero] at h
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos hq (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))) h
  have e := sub_eq_zero.mp he
  refine ⟨x,hx.1,e,?_, fun y => strict x y e⟩
  intro y hy
  by_contra hn
  exact (not_lt_of_ge (strict y x hy (Ne.symm hn)).le) (strict x y e hn)

/-- S and T give each entry's group. Refinement is pointwise inclusion.
No disjointness is required, so the result also covers overlapping groups. -/
def rangeVariance (a : K → ℝ) (c : ℝ) (S : Finset K) (h : S.Nonempty) :=
  c * S.sup' h (fun i => a i ^ 2)

omit [Fintype K] in
theorem refined_variance (a : K → ℝ) (c : ℝ) (hc : 0 ≤ c) {S T : Finset K}
    (hs : S.Nonempty) (ht : T.Nonempty) (h : S ⊆ T) :
    0 ≤ rangeVariance a c S hs ∧ rangeVariance a c S hs ≤ rangeVariance a c T ht := by
  obtain ⟨i, hi⟩ := hs
  exact ⟨mul_nonneg hc ((sq_nonneg _).trans (le_sup' (fun j => a j ^ 2) hi)),
    mul_le_mul_of_nonneg_left (sup'_le _ _ (fun j hj => le_sup' (fun k => a k ^ 2) (h hj))) hc⟩

theorem refinement_score (a b v w V W : I → ℝ)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ V i) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ W i) :
    (∑ i, (v i * b i^2 + w i * a i^2 + v i*w i)) ≤
      ∑ i, (V i * b i^2 + W i * a i^2 + V i*W i) :=
  sum_le_sum fun i _ => monotone_variances _ _ _ _ _ _ (hv i).1 (hw i).1 (hv i).2 (hw i).2

variable [Nonempty K]

/-- The entries have already been folded. The epigraph variables represent
squared group ranges. -/
def tightRange (a : I → K → ℝ) (i : I) :=
  univ.sup' univ_nonempty (fun k => a i k ^ 2)

omit [Fintype I] in
theorem tight_positive (a : I → K → ℝ) (ha : ∀ i, ∃ k, a i k ≠ 0) (i : I) :
    0 < tightRange a i := by
  obtain ⟨k,hk⟩ := ha i
  exact (sq_pos_of_ne_zero hk).trans_le (le_sup' (fun j => a i j ^ 2) (mem_univ k))

/-- P, Q are the opposite-factor energy sums including their leading
coefficients. C is zero or Kc². -/
def epiLoss (P Q C : ℝ) (r : I → ℝ) (s : J → ℝ) :=
  P * (∑ i, r i) + Q * (∑ j, s j) + C * ((∑ i, r i) * ∑ j, s j)

theorem epi_tight (a : I → K → ℝ) (b : J → K → ℝ) (P Q C : ℝ)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hc : 0 ≤ C) (r : I → ℝ) (s : J → ℝ)
    (hr : ∀ i k, a i k ^ 2 ≤ r i) (hs : ∀ j k, b j k ^ 2 ≤ s j) :
    epiLoss P Q C (tightRange a) (tightRange b) ≤ epiLoss P Q C r s := by
  let k : K := Classical.choice ‹Nonempty K›
  have ar : ∑ i, tightRange a i ≤ ∑ i, r i :=
    sum_le_sum fun i _ => sup'_le _ _ (fun t _ => hr i t)
  have as' : ∑ j, tightRange b j ≤ ∑ j, s j :=
    sum_le_sum fun j _ => sup'_le _ _ (fun t _ => hs j t)
  have nb : 0 ≤ ∑ j, tightRange b j := sum_nonneg fun j _ =>
    (sq_nonneg _).trans (le_sup' (fun t => b j t ^ 2) (mem_univ k))
  have nr : 0 ≤ ∑ i, r i := sum_nonneg fun i _ => (sq_nonneg _).trans (hr i k)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ar hp)
    (mul_le_mul_of_nonneg_left as' hq)) (mul_le_mul_of_nonneg_left (mul_le_mul ar as' nb nr) hc)

/-- Equality of attainable minimum values on an arbitrary reduced domain D.
This allows constraints on the fold without imposing bounds on epigraph slack. -/
theorem epigraph_minimum {X : Type*} (D : Set X) (a : X → I → K → ℝ)
    (b : X → J → K → ℝ) (P Q : X → ℝ) (C : ℝ)
    (hp : ∀ x ∈ D, 0 ≤ P x) (hq : ∀ x ∈ D, 0 ≤ Q x) (hc : 0 ≤ C) (m : ℝ) :
    IsLeast {v | ∃ x ∈ D, epiLoss (P x) (Q x) C (tightRange (a x)) (tightRange (b x)) = v} m ↔
    IsLeast {v | ∃ x ∈ D, ∃ r s, (∀ i k, a x i k ^ 2 ≤ r i) ∧
      (∀ j k, b x j k ^ 2 ≤ s j) ∧ epiLoss (P x) (Q x) C r s = v} m := by
  have la (x : X) (i : I) (k : K) : a x i k ^ 2 ≤ tightRange (a x) i :=
    le_sup' (fun t => a x i t ^ 2) (mem_univ k)
  have lb (x : X) (i : J) (k : K) : b x i k ^ 2 ≤ tightRange (b x) i :=
    le_sup' (fun t => b x i t ^ 2) (mem_univ k)
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,lo⟩
    refine ⟨⟨x,hx,_,_,la x,lb x,rfl⟩, ?_⟩
    rintro _ ⟨y,hy,r,s,hr,hs,rfl⟩
    exact (lo ⟨y,hy,rfl⟩).trans (epi_tight _ _ _ _ _ (hp y hy) (hq y hy) hc r s hr hs)
  · rintro ⟨⟨x,hx,r,s,hr,hs,rfl⟩,lo⟩
    refine ⟨⟨x,hx,le_antisymm (epi_tight _ _ _ _ _ (hp x hx) (hq x hx) hc r s hr hs)
      (lo ⟨x,hx,_,_,la x,lb x,rfl⟩)⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact lo ⟨y,hy,_,_,la y,lb y,rfl⟩

theorem block_coherence (a : I → K → ℝ) (E : ℝ)
    (hE : E = ∑ i, ∑ k, a i k ^ 2) (hp : 0 < E) :
    1 ≤ Fintype.card K * (∑ i, tightRange a i) / E ∧
    Fintype.card K * (∑ i, tightRange a i) / E ≤ (Fintype.card K : ℝ) := by
  constructor
  · rw [le_div_iff₀ hp, one_mul, hE, mul_sum]
    refine sum_le_sum fun i _ => ?_
    calc
      _ ≤ ∑ _ : K, tightRange a i := sum_le_sum fun k hk =>
        le_sup' (fun t => a i t ^ 2) hk
      _ = _ := by simp
  · rw [div_le_iff₀ hp, hE]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sup'_le _ _ fun k hk =>
      single_le_sum (f := fun j => a i j ^ 2) (fun j _ => sq_nonneg _) hk) (by positivity)

end Atlas.Preconditioning
