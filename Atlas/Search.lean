import Atlas.Supplement
import Atlas.Partitions
import Atlas.Ranges

/-! Finite budget selection and exact balanced-subset dynamic programming. -/
noncomputable section
namespace Atlas.Preconditioning
open Finset

variable {C G R I J K : Type*}

/-- Count distinct stored representations over the groups used by a candidate. -/
def copyCost [DecidableEq R] (groups : Finset G) (rep : C → G → R) (x : C) :=
  (groups.image (rep x)).card

def retained (candidates : Finset C) (cost : C → ℕ) (budget : ℕ)
    (predict : C → ℝ) (cut : ℝ) :=
  candidates.filter fun x => cost x ≤ budget ∧ predict x ≤ cut

/-- A predicted shortlist can be rescored on calibration data. The winner
has minimum measured loss, breaking ties by the number of copies. -/
theorem calibrated_frontier (s : Finset C) (cost : C → ℕ) (budget : ℕ)
    (predict measure : C → ℝ) (cut : ℝ)
    (h : ∃ x ∈ s, cost x ≤ budget ∧ predict x ≤ cut) :
    ∃ x ∈ s, cost x ≤ budget ∧ predict x ≤ cut ∧
      ∀ y ∈ s, cost y ≤ budget → predict y ≤ cut →
        measure x ≤ measure y ∧ (measure y ≤ measure x → cost x ≤ cost y) := by
  let a := retained s cost budget predict cut
  have ha : a.Nonempty := by
    obtain ⟨x,hx,e⟩ := h
    exact ⟨x,mem_filter.mpr ⟨hx,e⟩⟩
  obtain ⟨u,hu,lo⟩ := exists_min_image a measure ha
  obtain ⟨x,hx,best⟩ := exists_min_image (a.filter fun v => measure v ≤ measure u) cost
    ⟨u,mem_filter.mpr ⟨hu,le_rfl⟩⟩
  obtain ⟨xa,ex⟩ := mem_filter.mp hx
  obtain ⟨xs,xc,xp⟩ := mem_filter.mp xa
  refine ⟨x,xs,xc,xp,?_⟩
  intro y ys yc yp
  have ya : y ∈ a := mem_filter.mpr ⟨ys,yc,yp⟩
  exact ⟨ex.trans (lo y ya),fun le => best y (mem_filter.mpr ⟨ya,le.trans ex⟩)⟩

/-- The aligned variance fields from a group assignment. The coordinates
are paired by the contraction index and summed, including simultaneous noise. -/
def fieldScore [Fintype I] [Fintype J] [Fintype K]
    (a v : I → K → ℝ) (b w : J → K → ℝ) :=
  ∑ i, ∑ j, ∑ k, (v i k * b j k^2 + w j k * a i k^2 + v i k*w j k)

theorem score_refinement [Fintype I] [Fintype J] [Fintype K]
    (a v V : I → K → ℝ) (b w W : J → K → ℝ)
    (hv : ∀ i k, 0 ≤ v i k ∧ v i k ≤ V i k)
    (hw : ∀ j k, 0 ≤ w j k ∧ w j k ≤ W j k) :
    fieldScore a v b w ≤ fieldScore a V b W :=
  sum_le_sum fun i _ => sum_le_sum fun j _ =>
    refinement_score _ _ _ _ _ _ (hv i) (hw j)

/-- The state pairs record the cardinality and integer weight of a selected
sublist. Duplicate input weights remain distinct positions. -/
def balancedDP : List ℕ → Finset (ℕ × ℕ)
  | [] => {(0,0)}
  | x::xs => let prev := balancedDP xs
             prev ∪ prev.image (fun p => (p.1+1,p.2+x))

theorem balancedDP_iff (xs : List ℕ) (p : ℕ × ℕ) :
    p ∈ balancedDP xs ↔ ∃ ys : List ℕ, ys.Sublist xs ∧ (ys.length,ys.sum) = p := by
  induction xs generalizing p with
  | nil =>
    simp [balancedDP,eq_comm]
  | cons x xs ih =>
    rw [balancedDP,mem_union,mem_image]
    constructor
    · rintro (hp|⟨u,hu,rfl⟩)
      · obtain ⟨ys,hys,rfl⟩ := (ih _).mp hp
        exact ⟨ys,hys.cons x,rfl⟩
      · obtain ⟨ys,hys,rfl⟩ := (ih _).mp hu
        exact ⟨x::ys,hys.cons₂ x,by simp [Nat.add_comm]⟩
    · rintro ⟨ys,hys,rfl⟩
      cases hys with
      | cons _ e => exact Or.inl ((ih _).mpr ⟨_,e,rfl⟩)
      | cons₂ _ e => exact Or.inr ⟨_,(ih _).mpr ⟨_,e,rfl⟩,by simp [Nat.add_comm]⟩

theorem balancedDP_states (xs : List ℕ) :
    (balancedDP xs).card ≤ (xs.length+1)*(xs.sum+1) := by
  have h : balancedDP xs ⊆ range (xs.length+1) ×ˢ range (xs.sum+1) := by
    intro p hp
    obtain ⟨ys,hy,rfl⟩ := (balancedDP_iff xs _).mp hp
    have hw : ys.sum ≤ xs.sum := by
      clear hp
      induction hy with
      | slnil => exact le_rfl
      | cons x _ ih => simp; omega
      | cons₂ x _ ih => simpa using ih
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hy.length_le),
      mem_range.mpr (Nat.lt_succ_of_le hw)⟩
  simpa using card_le_card h

theorem balancedDP_decision (xs : List ℕ) :
    (∃ p ∈ balancedDP xs, 2*p.1 = xs.length ∧ 2*p.2 = xs.sum) ↔
    ∃ ys : List ℕ, ys.Sublist xs ∧ 2*ys.length = xs.length ∧ 2*ys.sum = xs.sum := by
  constructor
  · rintro ⟨p,hp,e⟩
    obtain ⟨ys,hy,rfl⟩ := (balancedDP_iff xs _).mp hp
    exact ⟨ys,hy,e⟩
  · rintro ⟨ys,hy,e⟩
    exact ⟨_,(balancedDP_iff xs _).mpr ⟨ys,hy,rfl⟩,e⟩
end Atlas.Preconditioning
