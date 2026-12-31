import Atlas.Supplement
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Fintype.Perm

/-!
# Random ties in scalar sorting

The two indices of a row are its profile and its copy. The two indices of
a position in the sorted array are its contiguous block and position within
that block. A uniform permutation sends positions to rows.
-/

noncomputable section
namespace Atlas.Preconditioning
open Finset Filter

/-- A uniform permutation takes any fixed set of positions to a uniform
subset of the same cardinality. Double-count the sum of an arbitrary statistic. -/
theorem permutation_sample {I : Type*} [DecidableEq I] [Fintype I]
    (s : Finset I) (F : Finset I → ℝ) :
    (∑ π : Equiv.Perm I, F (s.image π)) / Fintype.card (Equiv.Perm I) =
    (∑ t ∈ univ.powersetCard s.card, F t) /
      (Nat.choose (Fintype.card I) s.card : ℝ) := by
  let B := (univ : Finset I).powersetCard s.card
  have hb (t : Finset I) : t ∈ B ↔ t.card = s.card := by
    simp [B,mem_powersetCard]
  have same (t) (ht : t ∈ B) : (∑ π : Equiv.Perm I, F (t.image π)) =
      ∑ π : Equiv.Perm I, F (s.image π) := by
    let e : {x // x ∈ s} ≃ {x // x ∈ t} :=
      Fintype.equivOfCardEq (by simp [(hb t).mp ht])
    have h : s.image e.extendSubtype = t := by
      apply eq_of_subset_of_card_le
      · exact image_subset_iff.mpr (fun x hx => e.extendSubtype_mem x hx)
      · rw [card_image_of_injective _ e.extendSubtype.injective, (hb t).mp ht]
    apply Fintype.sum_equiv (Equiv.mulRight e.extendSubtype)
    intro π
    conv_lhs => rw [← h,image_image]
    rfl
  have perm (π : Equiv.Perm I) : (∑ t ∈ B, F (t.image π)) = ∑ t ∈ B, F t := by
    refine sum_bij' (fun t _ => t.image π) (fun t _ => t.image π.symm) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      rw [hb,card_image_of_injective _ π.injective]
      exact (hb t).mp ht
    · intro t ht
      rw [hb,card_image_of_injective _ π.symm.injective]
      exact (hb t).mp ht
    · intro t _
      simp [image_image,Function.comp_def]
    · intro t _
      simp [image_image,Function.comp_def]
    · exact fun _ _ => rfl
  have double : (∑ t ∈ B, ∑ π : Equiv.Perm I, F (t.image π)) =
      ∑ t ∈ B, ∑ π : Equiv.Perm I, F (s.image π) := sum_congr rfl same
  rw [sum_comm] at double
  simp_rw [perm] at double
  rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at double
  have cb : B.card = Nat.choose (Fintype.card I) s.card := by
    unfold B
    rw [card_powersetCard,card_univ]
  rw [cb] at double
  have p : 0 < (Fintype.card (Equiv.Perm I) : ℝ) := by positivity
  have q : 0 < (Nat.choose (Fintype.card I) s.card : ℝ) := by
    exact_mod_cast Nat.choose_pos (card_le_univ s)
  apply (div_eq_div_iff p.ne' q.ne').mpr
  rw [mul_comm,mul_comm _ (Fintype.card (Equiv.Perm I) : ℝ)]
  exact double.symm

section Profiles
variable {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K]

def classRows (j : J) : Finset (J × J) := {j} ×ˢ univ

def absentRows (j : J) : Finset (J × J) := (classRows j)ᶜ

def present (s : Finset (J × J)) (j : J) : ℝ :=
  1 - if s ⊆ absentRows j then 1 else 0

def occupancy (s : Finset (J × J)) : ℝ := ∑ j, present s j

omit [DecidableEq J] in
theorem classRows_card (j : J) : (classRows j).card = Fintype.card J := by
  simp [classRows]

theorem absentRows_card (j : J) :
    (absentRows j).card = (Fintype.card J)^2 - Fintype.card J := by
  rw [absentRows,card_compl,classRows_card,Fintype.card_prod,pow_two]

theorem present_of_mem {s : Finset (J × J)} {p : J × J} (hp : p ∈ s) :
    present s p.1 = 1 := by
  have h : ¬ s ⊆ absentRows p.1 := by
    intro e
    have := e hp
    simp [absentRows,classRows] at this
  simp [present,h]

omit [Fintype K] in
/-- One coordinate of the squared block range. At most one profile has
nonzero magnitude there. -/
theorem profile_max (z : J → K → ℝ)
    (hd : ∀ j l k, j ≠ l → z j k ≠ 0 → z l k = 0)
    (s : Finset (J × J)) (hs : s.Nonempty) (k : K) :
    s.sup' hs (fun p => z p.1 k ^ 2) = ∑ j, present s j * z j k ^ 2 := by
  by_cases h : ∀ j, z j k = 0
  · simp only [h,zero_pow (by norm_num : 2 ≠ 0),mul_zero,sum_const_zero]
    exact sup'_eq_of_forall hs _ (fun p _ => rfl)
  push_neg at h
  obtain ⟨j,hj⟩ := h
  rw [sum_eq_single j]
  · by_cases h : s ⊆ absentRows j
    · rw [present,if_pos h,sub_self,zero_mul]
      apply sup'_eq_of_forall
      intro p hp
      have hh := h hp
      simp only [absentRows,classRows,mem_compl,mem_product,mem_singleton,mem_univ,and_true] at hh
      rw [hd j p.1 k (Ne.symm hh) hj]
      norm_num
    · rw [present,if_neg h,sub_zero,one_mul]
      apply le_antisymm
      · apply sup'_le
        intro p hp
        by_cases e : j = p.1
        · rw [e]
        · rw [hd j p.1 k e hj]
          simpa using sq_nonneg (z j k)
      · obtain ⟨p,hp,ep⟩ := not_subset.mp h
        simp only [absentRows,classRows,mem_compl,mem_product,mem_singleton,mem_univ,and_true,not_not] at ep
        rw [← ep]
        exact le_sup' (fun p : J × J => z p.1 k ^ 2) hp
  · intro l _ hl
    rw [hd j l k (Ne.symm hl) hj]
    simp
  · simp

/-- Block objective with uniform opposite-factor weights. -/
def profileCost (z : J → K → ℝ) (s : Finset (J × J)) : ℝ :=
  if hs : s.Nonempty then (s.card:ℝ) * ∑ k, s.sup' hs (fun p => z p.1 k ^ 2)
  else 0

theorem profile_cost_occupancy (z : J → K → ℝ)
    (hu : ∀ j, ∑ k, z j k ^ 2 = 1)
    (hd : ∀ j l k, j ≠ l → z j k ≠ 0 → z l k = 0) (s : Finset (J × J)) :
    profileCost z s = (s.card : ℝ) * occupancy s := by
  unfold profileCost
  split
  next hs =>
    simp_rw [profile_max z hd s hs]
    rw [sum_comm]
    simp_rw [← mul_sum,hu,mul_one]
    rfl
  next hs =>
    rw [not_nonempty_iff_eq_empty.mp hs]
    simp

omit [DecidableEq J] in
/-- Every partition pays at least one per row. The cardinality identity
alone suffices for the lower bound, even without a fixed block size. -/
theorem profile_cost_lower (z : J → K → ℝ) (hu : ∀ j, ∑ k, z j k ^ 2 = 1)
    {L : Type*} [Fintype L] (S : L → Finset (J × J))
    (hc : ∑ l, (S l).card = (Fintype.card J)^2) :
    (Fintype.card J:ℝ)^2 ≤ ∑ l, profileCost z (S l) := by
  have he : (∑ l, ((S l).card:ℝ)) = (Fintype.card J:ℝ)^2 := by exact_mod_cast hc
  rw [← he]
  apply sum_le_sum
  intro l _
  unfold profileCost
  split
  next hs =>
    obtain ⟨p,hp⟩ := hs
    apply le_mul_of_one_le_right (by positivity)
    rw [← hu p.1]
    exact sum_le_sum fun k _ => le_sup' (fun p => z p.1 k ^ 2) hp
  next hs =>
    simp [not_nonempty_iff_eq_empty.mp hs]

def sortedCost (z : J → K → ℝ) (π : Equiv.Perm (J × J)) : ℝ :=
  ∑ j, profileCost z ((classRows j).image π)

theorem profile_pure [Nonempty J] (z : J → K → ℝ) (hu : ∀ j, ∑ k, z j k ^ 2 = 1) :
    sortedCost z 1 = (Fintype.card J:ℝ)^2 := by
  have hp (j : J) : profileCost z (classRows j) = (Fintype.card J:ℝ) := by
    have ne : (classRows j).Nonempty := ⟨(j,j), by simp [classRows]⟩
    have h (k : K) : (classRows j).sup' ne (fun p => z p.1 k ^ 2) = z j k ^ 2 := by
      apply sup'_eq_of_forall
      intro p hp
      simp only [classRows,mem_product,mem_singleton,mem_univ,and_true] at hp
      rw [hp]
    rw [profileCost,dif_pos ne,classRows_card]
    simp_rw [h,hu,mul_one]
  unfold sortedCost
  have e (s : Finset (J × J)) : s.image (1 : Equiv.Perm (J × J)) = s := by
    exact image_id
  simp_rw [e,hp]
  rw [sum_const,card_univ,nsmul_eq_mul,pow_two]

theorem permutation_occupancy (j : J) :
    (∑ π : Equiv.Perm (J × J), occupancy ((classRows j).image π)) /
        Fintype.card (Equiv.Perm (J × J)) =
      (Fintype.card J:ℝ) * (1 -
        (Nat.choose ((Fintype.card J)^2 - Fintype.card J) (Fintype.card J):ℝ) /
        Nat.choose ((Fintype.card J)^2) (Fintype.card J)) := by
  have h := card_le_univ (classRows j)
  rw [classRows_card,Fintype.card_prod,← pow_two] at h
  have q : (Nat.choose ((univ : Finset (J × J)).card) (Fintype.card J):ℝ) ≠ 0 := by
    rw [card_univ,Fintype.card_prod,← pow_two]
    exact_mod_cast (Nat.choose_pos h).ne'
  have he := expected_occupancy univ absentRows (Fintype.card J) _
    (fun _ => subset_univ _) (fun l : J => absentRows_card l) q
  rw [card_univ,Fintype.card_prod,← pow_two] at he
  rw [permutation_sample,classRows_card,Fintype.card_prod,← pow_two]
  exact he

/-- Equation (13) as the actual expectation over all tie permutations. -/
theorem sorting_expected_ratio [Nonempty J] (z : J → K → ℝ)
    (hu : ∀ j, ∑ k, z j k ^ 2 = 1)
    (hd : ∀ j l k, j ≠ l → z j k ≠ 0 → z l k = 0) :
    (∑ π : Equiv.Perm (J × J), sortedCost z π / sortedCost z 1) /
        Fintype.card (Equiv.Perm (J × J)) =
      (Fintype.card J:ℝ) * (1 -
        (Nat.choose ((Fintype.card J)^2 - Fintype.card J) (Fintype.card J):ℝ) /
        Nat.choose ((Fintype.card J)^2) (Fintype.card J)) := by
  have p : 0 < (Fintype.card J : ℝ) := by positivity
  rw [profile_pure z hu]
  unfold sortedCost
  simp_rw [profile_cost_occupancy z hu hd,
    fun (π : Equiv.Perm (J × J)) (j : J) => card_image_of_injective (classRows j) π.injective,
    classRows_card]
  rw [← sum_div,div_right_comm,sum_comm,sum_div]
  simp_rw [← mul_sum,mul_div_assoc,permutation_occupancy]
  rw [sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

end Profiles

/-- Probability of missing a specified class, sampling without replacement. -/
def missProbability (g : ℕ) : ℝ :=
  (Nat.choose (g^2-g) g : ℝ) / (Nat.choose (g^2) g : ℝ)

def drawFactor (g i : ℕ) : ℝ :=
  ((g^2-g-i : ℕ) : ℝ) / ((g^2-i : ℕ) : ℝ)

theorem miss_product (g : ℕ) :
    missProbability g = ∏ i ∈ range g, drawFactor g i := by
  unfold missProbability drawFactor
  rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    ← Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul]
  have h : (g.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos g).ne'
  rw [mul_div_mul_left _ _ h]

/-- Logarithmic bounds on a single conditional probability of avoiding a
class, after i rows have been drawn outside it. -/
theorem log_draw_bound {g i : ℕ} (hg : 3 ≤ g) (hi : i < g) :
    0 < drawFactor g i ∧
    -1 / ((g:ℝ)-2) ≤ Real.log (drawFactor g i) ∧
    Real.log (drawFactor g i) ≤ -1 / (g:ℝ) := by
  have z : (3:ℝ) ≤ g := by exact_mod_cast hg
  have y : (i:ℝ) < g := by exact_mod_cast hi
  have ge : (0:ℝ) < g := by linarith
  have gp : (0:ℝ) < g - 2 := by linarith
  have hgi : i ≤ g^2-g := by
    have : 2*g ≤ g^2 := by nlinarith
    omega
  have hgg : g ≤ g^2 := by nlinarith
  have hbi : i ≤ g^2 := by omega
  let A : ℝ := (g:ℝ)^2 - g - i
  let B : ℝ := (g:ℝ)^2 - i
  have ha : 0 < A := by unfold A; nlinarith
  have hb : 0 < B := by unfold B; nlinarith
  have hab : B = A + g := by unfold A B; ring
  have he : drawFactor g i = A / B := by
    rw [drawFactor,Nat.cast_sub hgi,Nat.cast_sub hgg,Nat.cast_sub hbi,Nat.cast_pow]
  rw [he]
  have hp := div_pos ha hb
  refine ⟨hp,?_,?_⟩
  · have l := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv,inv_div] at l
    have q : B / A - 1 = (g:ℝ) / A := by field_simp; linarith
    have h : (g:ℝ) / A ≤ 1 / ((g:ℝ) - 2) := by
      rw [div_le_div_iff₀ ha gp]
      unfold A
      linarith
    rw [q] at l
    rw [neg_div]
    linarith
  · apply (Real.log_le_sub_one_of_pos hp).trans
    have e : A / B - 1 = -(g:ℝ) / B := by field_simp; linarith
    rw [e,div_le_div_iff₀ hb ge]
    unfold B
    linarith [Nat.cast_nonneg (α := ℝ) i]

theorem log_miss_bound (g : ℕ) (hg : 3 ≤ g) :
    0 < missProbability g ∧
    -1 - 2 / ((g:ℝ)-2) ≤ Real.log (missProbability g) ∧
    Real.log (missProbability g) ≤ -1 := by
  have z : (3:ℝ) ≤ g := by exact_mod_cast hg
  have p : (0:ℝ) < g := by linarith
  have q : (0:ℝ) < g-2 := by linarith
  have h (i) (hi : i ∈ range g) := log_draw_bound hg (mem_range.mp hi)
  rw [miss_product,Real.log_prod _ _ (fun i hi => (h i hi).1.ne')]
  refine ⟨prod_pos (fun i hi => (h i hi).1),?_,?_⟩
  · apply le_trans _ (sum_le_sum (fun i hi => (h i hi).2.1))
    rw [sum_const,card_range,nsmul_eq_mul]
    apply le_of_eq
    field_simp
  · apply (sum_le_sum (fun i hi => (h i hi).2.2)).trans
    rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ p.ne']

/-- The absent-class probability tends to exp(-1). -/
theorem miss_limit : Tendsto missProbability atTop (nhds (Real.exp (-1))) := by
  have h : Tendsto (fun g : ℕ => (g:ℝ) - 2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    have n : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [n.eventually (eventually_ge_atTop (b+2))] with g hg
    linarith
  have he : Tendsto (fun g : ℕ => 2 / ((g:ℝ) - 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h
  have lo : Tendsto (fun g : ℕ => -1 - 2 / ((g:ℝ) - 2)) atTop (nhds (-1)) := by
    simpa using (he.const_sub (-1))
  have lt : Tendsto (fun g => Real.log (missProbability g)) atTop (nhds (-1)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 3] with g hg using (log_miss_bound g hg).2.1
    · filter_upwards [eventually_ge_atTop 3] with g hg using (log_miss_bound g hg).2.2
  apply lt.rexp.congr'
  filter_upwards [eventually_ge_atTop 3] with g hg using Real.exp_log (log_miss_bound g hg).1

/-- The little-o statement in (13), expressed as the limit after
normalization by g. -/
theorem sorting_loss_limit :
    Tendsto (fun g : ℕ => (g:ℝ) * (1 - missProbability g) / g)
      atTop (nhds (1 - Real.exp (-1))) := by
  apply (miss_limit.const_sub 1).congr'
  filter_upwards [eventually_gt_atTop 0] with g hg
  have h : (g:ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ h]

/-- A concrete tied-key family with K = g, using one coordinate per
profile. All rows also have the same infinity norm. -/
def tiedProfiles (g : ℕ) (j k : Fin g) : ℝ := if j = k then 1 else 0

theorem tied_unit (g : ℕ) (j : Fin g) :
    ∑ k, tiedProfiles g j k ^ 2 = 1 := by
  simp [tiedProfiles]

theorem tied_disjoint (g : ℕ) (j l k : Fin g)
    (h : j ≠ l) (e : tiedProfiles g j k ≠ 0) : tiedProfiles g l k = 0 := by
  have hj : j = k := by simpa [tiedProfiles] using e
  subst k
  simp [tiedProfiles,Ne.symm h]

def meanTieLoss (g : ℕ) : ℝ :=
  (∑ π : Equiv.Perm (Fin g × Fin g), sortedCost (tiedProfiles g) π /
    sortedCost (tiedProfiles g) 1) / Fintype.card (Equiv.Perm (Fin g × Fin g))

/-- The optimum for the constructed family, attained by the identity
ordering and valid even against arbitrary partitions of the row set. -/
theorem tied_optimum (g : ℕ) (hg : 0 < g) :
    sortedCost (tiedProfiles g) 1 = (g:ℝ)^2 ∧
    ∀ π, sortedCost (tiedProfiles g) 1 ≤ sortedCost (tiedProfiles g) π := by
  letI : Nonempty (Fin g) := ⟨⟨0,hg⟩⟩
  rw [profile_pure _ (tied_unit g),Fintype.card_fin]
  refine ⟨rfl,fun π => ?_⟩
  have h := profile_cost_lower _ (tied_unit g)
    (fun j => (classRows j).image π) (by
      simp only [fun j => card_image_of_injective (classRows j) π.injective,classRows_card,
        sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,pow_two])
  rw [Fintype.card_fin] at h
  exact h

theorem tied_expectation (g : ℕ) (hg : 0 < g) :
    meanTieLoss g = (g:ℝ) * (1 - missProbability g) := by
  letI : Nonempty (Fin g) := ⟨⟨0,hg⟩⟩
  simpa only [meanTieLoss,missProbability,Fintype.card_fin] using
    sorting_expected_ratio _ (tied_unit g) (tied_disjoint g)

/-- The limit applies to the permutation average itself. -/
theorem tied_expectation_limit :
    Tendsto (fun g : ℕ => meanTieLoss g / g) atTop (nhds (1 - Real.exp (-1))) := by
  apply sorting_loss_limit.congr'
  filter_upwards [eventually_gt_atTop 0] with g hg
  rw [tied_expectation g hg]

end Atlas.Preconditioning
