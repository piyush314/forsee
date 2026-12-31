import Atlas.Preconditioning
import Atlas.Supplement
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Deriv

/-! The identity-fold test (9). Each range or energy sum is represented as a
finite sum of maxima of exponential monomials. For energy sums repeat the
same monomial at every position in the inner maximum. For the A and B terms
use exponents +2xₖ and −2xₖ respectively. -/
noncomputable section
namespace Atlas.Preconditioning
open Finset Real Topology Filter

variable {I J K V : Type*} [Fintype I] [Fintype J] [Fintype K] [Nonempty K]
  [AddCommGroup V] [Module ℝ V]

structure Envelope (I K V : Type*) [AddCommGroup V] [Module ℝ V] where
  a : I → K → ℝ
  u : I → K → V →ₗ[ℝ] ℝ
  nn : ∀ i k, 0 ≤ a i k

namespace Envelope
variable (A : Envelope I K V)

def row (i : I) (x : V) := univ.sup' univ_nonempty (fun k => A.a i k * exp (A.u i k x))
def value (x : V) := ∑ i, A.row i x

def face (i : I) := univ.filter (fun k => A.a i k = A.row i 0)

omit [Fintype I] in
theorem face_nonempty (i : I) : (A.face i).Nonempty := by
  obtain ⟨k,hk,e⟩ := exists_mem_eq_sup' univ_nonempty
    (fun k => A.a i k * exp (A.u i k 0))
  exact ⟨k,mem_filter.mpr ⟨hk,by simpa [row] using e.symm⟩⟩

def activeSlope (i : I) (d : V) :=
  A.row i 0 * (A.face i).sup' (A.face_nonempty i) (fun k => A.u i k d)

def change (d : V) := ∑ i, A.activeSlope i d

omit [Fintype I] in
theorem active_derivative (i : I) (d : V) :
    HasDerivWithinAt (fun t : ℝ => A.row i (t • d)) (A.activeSlope i d) (Set.Ici 0) 0 := by
  obtain ⟨k,hk,ek⟩ := exists_mem_eq_sup' (A.face_nonempty i) (fun k => A.u i k d)
  have ak := (mem_filter.mp hk).2
  let F := fun (j : K) (t : ℝ) => A.a i j * exp (t * A.u i j d)
  have near : ∀ᶠ t in 𝓝[Set.Ici (0:ℝ)] 0, ∀ j, F j t ≤ F k t := by
    apply eventually_all.mpr
    intro j
    by_cases h : A.a i j = A.row i 0
    · have hj : A.u i j d ≤ A.u i k d := by
        rw [← ek]
        exact le_sup' (fun l => A.u i l d) (mem_filter.mpr ⟨mem_univ j,h⟩)
      filter_upwards [self_mem_nhdsWithin] with t ht
      unfold F
      rw [h, ← ak]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj ht)) (A.nn i k)
    · have hle : A.a i j ≤ A.row i 0 := by
        simpa [row] using (le_sup' (fun l => A.a i l * exp (A.u i l 0)) (mem_univ j))
      have cont (l : K) : ContinuousAt (F l) 0 := by unfold F; fun_prop
      have e : F j 0 < F k 0 := by simpa [F,ak] using lt_of_le_of_ne hle h
      exact ((cont j).eventually_lt (cont k) e).filter_mono nhdsWithin_le_nhds |>.mono
        (fun _ hlt => hlt.le)
  have der : HasDerivAt (F k) (A.activeSlope i d) 0 := by
    unfold activeSlope
    rw [ek,← ak]
    simpa [F] using ((((hasDerivAt_id' (0:ℝ)).mul_const (A.u i k d)).exp).const_mul (A.a i k))
  apply der.hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [near] with t ht
    simp only [row, map_smul, smul_eq_mul]
    exact le_antisymm (sup'_le _ _ (fun j _ => ht j)) (le_sup' (fun j => F j t) (mem_univ k))
  · simp [F,ak]

theorem slope_sum (d : V) :
    HasDerivWithinAt (fun t : ℝ => A.value (t • d)) (A.change d) (Set.Ici 0) 0 :=
  HasDerivWithinAt.sum (u := univ) (fun i _ => A.active_derivative i d)

def selectValue (k : I → K) (x : V) := ∑ i, A.a i (k i) * exp (A.u i (k i) x)

theorem select_bounds (k : I → K) (x : V) :
    0 ≤ A.selectValue k x ∧ A.selectValue k x ≤ A.value x := by
  exact ⟨sum_nonneg fun i _ => mul_nonneg (A.nn _ _) (exp_pos _).le,
    sum_le_sum fun i _ => le_sup' (fun j => A.a i j * exp (A.u i j x)) (mem_univ (k i))⟩

theorem attain (x : V) : ∃ k, A.value x = A.selectValue k x := by
  choose k _ hk using fun i => exists_mem_eq_sup' univ_nonempty
    (fun j => A.a i j * exp (A.u i j x))
  exact ⟨k,sum_congr rfl fun i _ => hk i⟩

theorem product_convex (B : Envelope J K V) :
    ConvexOn ℝ Set.univ (fun x => A.value x * B.value x) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨k,hk⟩ := A.attain (a • x + b • y)
  obtain ⟨l,hl⟩ := B.attain (a • x + b • y)
  have cv : ConvexOn ℝ Set.univ (fun z => A.selectValue k z * B.selectValue l z) :=
    gp_product _ _ (fun i => A.nn i (k i)) (fun j => B.nn j (l j))
      (fun i => A.u i (k i)) (fun j => B.u j (l j))
  have le (z : V) : A.selectValue k z * B.selectValue l z ≤ A.value z * B.value z := by
    obtain ⟨h1,h2⟩ := A.select_bounds k z
    obtain ⟨h3,h4⟩ := B.select_bounds l z
    exact mul_le_mul h2 h4 h3 (h1.trans h2)
  dsimp only
  rw [hk,hl]
  exact (cv.2 hx hy ha hb hab).trans (add_le_add (mul_le_mul_of_nonneg_left (le x) ha)
    (mul_le_mul_of_nonneg_left (le y) hb))

/-- Exact epigraph reformulation. The active sets are fixed at x = 0, hence
the inequalities indexed by i,k and the final bound are linear in d,t,s. -/
theorem active_epigraph (d : V) (s : ℝ) :
    A.change d ≤ s ↔ ∃ t : I → ℝ, (∀ i, ∀ k ∈ A.face i, A.u i k d ≤ t i) ∧
      ∑ i, A.row i 0 * t i ≤ s := by
  constructor
  · intro h
    exact ⟨fun i => (A.face i).sup' (A.face_nonempty i) (fun k => A.u i k d),
      fun i _ hk => le_sup' (fun k => A.u i k d) hk, h⟩
  · rintro ⟨t,ht,hs⟩
    refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sup'_le _ _ (ht i)) ?_) hs
    obtain ⟨j,hj⟩ := A.face_nonempty i
    rw [← (mem_filter.mp hj).2]
    exact A.nn _ _

end Envelope

variable {L N : Type*} [Fintype L] [Fintype N]
variable (A : Envelope I K V) (B : Envelope J K V)
  (P : Envelope L K V) (Q : Envelope N K V) (c e : ℝ)

def reducedFold (x : V) :=
  c*(A.value x * Q.value x + B.value x * P.value x) + e*(A.value x * B.value x)

def foldSlope (d : V) :=
  c * (A.change d * Q.value 0 + A.value 0 * Q.change d +
       (B.change d * P.value 0 + B.value 0 * P.change d)) +
  e * (A.change d * B.value 0 + A.value 0 * B.change d)

theorem reduced_convex (hc : 0 ≤ c) (he : 0 ≤ e) :
    ConvexOn ℝ Set.univ (reducedFold A B P Q c e) := by
  exact (((A.product_convex Q).add (B.product_convex P)).smul hc).add
    ((A.product_convex B).smul he)

theorem fold_derivative (d : V) :
    HasDerivWithinAt (fun t : ℝ => reducedFold A B P Q c e (t • d))
      (foldSlope A B P Q c e d) (Set.Ici 0) 0 := by
  have a := A.slope_sum d
  have b := B.slope_sum d
  simpa only [zero_smul, reducedFold, foldSlope] using
    ((((a.mul (Q.slope_sum d)).add (b.mul (P.slope_sum d))).const_mul c).add ((a.mul b).const_mul e))

/-- A direction set D can, for example, be the centered unit box. The tested
directions are closed under attenuation. Only positive slopes on the right
are needed, including at ties. -/
theorem identity_criterion (F D' : V → ℝ) (D : Set V)
    (conv : ConvexOn ℝ Set.univ F)
    (der : ∀ d, HasDerivWithinAt (fun t : ℝ => F (t • d)) (D' d) (Set.Ici 0) 0)
    (closed : ∀ d ∈ D, ∀ t : ℝ, 0 < t → t ≤ 1 → t • d ∈ D) :
    (∀ d ∈ D, F 0 ≤ F d) ↔ ∀ d ∈ D, 0 ≤ D' d := by
  constructor
  · intro best d hd
    have lim := hasDerivWithinAt_iff_tendsto_slope.mp (der d)
    rw [Set.Ici_diff_left] at lim
    apply ge_of_tendsto lim
    have h : ∀ᶠ t in 𝓝[Set.Ioi (0:ℝ)] 0, t < 1 :=
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, h] with t ht ht'
    rw [slope_def_field, zero_smul, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (best _ (closed d hd t ht ht'.le))) (le_of_lt ht)
  · intro test d hd
    have cv : ConvexOn ℝ (Set.Ici (0:ℝ)) (fun t : ℝ => F (t • d)) := by
      refine ⟨convex_Ici _,?_⟩
      intro x _ y _ a b ha hb hab
      simp only [smul_eq_mul,add_smul,mul_smul]
      exact conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    have h := (test d hd).trans (cv.le_slope_of_hasDerivWithinAt (Set.left_mem_Ici)
      (show (1:ℝ) ∈ Set.Ici (0:ℝ) by exact (zero_le_one : (0:ℝ) ≤ 1)) zero_lt_one (der d))
    simpa [slope_def_field] using h

theorem identity_fold (hc : 0 ≤ c) (he : 0 ≤ e) (D : Set V)
    (closed : ∀ d ∈ D, ∀ t : ℝ, 0 < t → t ≤ 1 → t • d ∈ D) :
    (∀ d ∈ D, reducedFold A B P Q c e 0 ≤ reducedFold A B P Q c e d) ↔
    ∀ d ∈ D, 0 ≤ foldSlope A B P Q c e d :=
  identity_criterion _ _ D (reduced_convex A B P Q c e hc he)
    (fold_derivative A B P Q c e) closed

omit [Module ℝ V] in
theorem slope_minimum {f : V → ℝ} {D : Set V} (h0 : (0:V) ∈ D) (hf : f 0 = 0)
    {m : ℝ} (h : IsLeast (f '' D) m) :
    ((∀ d ∈ D, 0 ≤ f d) ↔ m = 0) ∧ ((∃ d ∈ D, f d < 0) ↔ m < 0) := by
  obtain ⟨⟨x,hx,rfl⟩,hl⟩ := h
  refine ⟨⟨fun b => le_antisymm (hl ⟨0,h0,hf⟩) (b x hx), ?_⟩,⟨?_,fun e => ⟨x,hx,e⟩⟩⟩
  · intro e d hd
    exact e ▸ (hl ⟨d,hd,rfl⟩ : f x ≤ f d)
  · rintro ⟨d,hd,hneg⟩
    exact (hl ⟨d,hd,rfl⟩).trans_lt hneg


theorem Envelope.zero_change : A.change 0 = 0 := by
  simp [Envelope.change,Envelope.activeSlope]

theorem Envelope.continuous_change {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (T : Envelope I K V) : Continuous T.change := by
  unfold Envelope.change
  refine continuous_finset_sum _ fun i _ => ?_
  have h : Continuous ((T.face i).sup' (T.face_nonempty i) (fun k => (T.u i k : V → ℝ))) :=
    Continuous.finset_sup' _ (fun k _ => (T.u i k).continuous_of_finiteDimensional)
  simpa only [Envelope.activeSlope, Finset.sup'_apply] using
    (continuous_const (y := T.row i 0)).mul h

def centeredBox (K : Type*) [Fintype K] : Set (K → ℝ) :=
  Set.Icc (fun _ => -1) (fun _ => 1) ∩ {d | ∑ k, d k = 0}

omit [Nonempty K] in
theorem centered_zero : (0 : K → ℝ) ∈ centeredBox K :=
  ⟨⟨fun _ => by simp, fun _ => by simp⟩,by simp⟩

omit [Nonempty K] in
theorem centered_closed (d : K → ℝ) (h : d ∈ centeredBox K) (t : ℝ)
    (ht : 0 < t) (ht' : t ≤ 1) : t • d ∈ centeredBox K := by
  refine ⟨⟨fun k => ?_,fun k => ?_⟩,?_⟩
  · change -1 ≤ t * d k
    linarith [mul_le_mul_of_nonneg_left (show -1 ≤ d k from h.1.1 k) ht.le]
  · change t * d k ≤ 1
    linarith [mul_le_mul_of_nonneg_left (show d k ≤ 1 from h.1.2 k) ht.le]
  · change ∑ k, t * d k = 0
    rw [← mul_sum, show ∑ k, d k = 0 from h.2,mul_zero]

omit [Nonempty K] in
theorem centered_min (f : (K → ℝ) → ℝ) (hf : Continuous f) :
    ∃ m, IsLeast (f '' centeredBox K) m := by
  have h : IsCompact (centeredBox K) := isCompact_Icc.inter_right
    (isClosed_eq (continuous_finset_sum _ fun k _ => continuous_apply k) continuous_const)
  obtain ⟨x,hx,hm⟩ := h.exists_isMinOn ⟨0,centered_zero⟩ hf.continuousOn
  refine ⟨f x,⟨x,hx,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hm hy

/-- Proposition 4.2. The minimum of the linearized epigraph on the normalized
box detects both identity optimality and the existence of a strict improvement. -/
theorem centered_identity (A : Envelope I K (K → ℝ)) (B : Envelope J K (K → ℝ))
    (P : Envelope L K (K → ℝ)) (Q : Envelope N K (K → ℝ)) (hc : 0 ≤ c) (he : 0 ≤ e) :
    let F := reducedFold A B P Q c e
    ∃ m, IsLeast (foldSlope A B P Q c e '' centeredBox K) m ∧
      ((∀ d ∈ centeredBox K, F 0 ≤ F d) ↔ m = 0) ∧
      ((∃ d ∈ centeredBox K, F d < F 0) ↔ m < 0) := by
  intro F
  have cont : Continuous (foldSlope A B P Q c e) := by
    unfold foldSlope
    have a := A.continuous_change
    have b := B.continuous_change
    have p := P.continuous_change
    have q := Q.continuous_change
    fun_prop
  obtain ⟨m,hm⟩ := centered_min _ cont
  have s := slope_minimum centered_zero (by simp [foldSlope, Envelope.zero_change]) hm
  have eq := identity_fold A B P Q c e hc he _ centered_closed
  refine ⟨m,hm,eq.trans s.1,?_⟩
  rw [← s.2]
  simpa only [not_forall, not_le, exists_prop] using not_iff_not.mpr eq
end Atlas.Preconditioning
