import Atlas.Preconditioning

/-! The combinatorial reductions in Appendix D. -/
noncomputable section
namespace Atlas.Preconditioning
open Finset Real
variable {I : Type*} [Fintype I]

/-- One augmented item and one dummy for every input item. -/
def paddedItem (x : I → ℕ) (u : I × Bool) : ℕ :=
  1 + if u.2 then x u.1 else 0

theorem padded_weight (x : I → ℕ) (s : I × Bool → Bool) :
    (∑ u, if s u then paddedItem x u else 0) =
    (∑ u, if s u then 1 else 0) + ∑ i, if s (i,true) then x i else 0 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [paddedItem, if_true, Bool.false_eq_true, if_false, add_zero]
  split_ifs <;> omega

theorem padded_total (x : I → ℕ) :
    (∑ u, paddedItem x u) = 2*Fintype.card I + ∑ i, x i := by
  simpa [Fintype.card_prod, mul_comm] using padded_weight x (fun _ => true)

theorem balanced_reduction (x : I → ℕ) :
    (∃ s : I → Bool, 2 * (∑ i, if s i then x i else 0) = ∑ i, x i) ↔
    (∃ t : I × Bool → Bool, (∑ u, if t u then 1 else 0) = Fintype.card I ∧
      2 * (∑ u, if t u then paddedItem x u else 0) = ∑ u, paddedItem x u) := by
  constructor
  · rintro ⟨s,hs⟩
    let t : I × Bool → Bool := fun u => if u.2 then s u.1 else !(s u.1)
    have hc : (∑ u, if t u then 1 else 0) = Fintype.card I := by
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ _ : I, (1 : ℕ) := by
          refine sum_congr rfl fun i _ => ?_
          cases h : s i <;> simp [Fintype.sum_bool,t,h]
        _ = _ := by simp
    refine ⟨t,hc,?_⟩
    rw [padded_weight, padded_total, hc, mul_add, ← hs]
    rfl
  · rintro ⟨t,hc,ht⟩
    rw [padded_weight, padded_total, hc, mul_add] at ht
    exact ⟨fun i => t (i,true), Nat.add_left_cancel ht⟩

/-- The same threshold test as the real-valued objective, without division.
The integer form can be used by a certificate checker. -/
theorem integer_threshold (y W : ℕ) (h : y ≤ W) :
    2 * (y^2 + (W-y)^2) ≤ W^2 ↔ 2*y = W := by
  have e : 2 * ((y:ℝ)^2 + ((W:ℝ)-y)^2) ≤ (W:ℝ)^2 ↔ 2*(y:ℝ) = W := by
    rw [← equal_partition]
    constructor <;> intro hh <;> linarith
  rw [← Nat.cast_sub h] at e
  exact_mod_cast e

variable {X : Type*} [PseudoMetricSpace X]

/-- After g steps, append the farthest point. The final radius is bounded
by every insertion distance. This follows directly from the greedy choice
at each stage, by comparison with the last point. -/
theorem greedy_separation (g : ℕ) (c : Fin (g+1) → X) (r : ℝ)
    (last : ∀ j, j < Fin.last g → r ≤ dist (c (Fin.last g)) (c j))
    (greedy : ∀ i j, j < i → ∀ y : X, ∃ k, k < i ∧ dist y (c k) ≤ dist (c i) (c j)) :
    ∀ i j, i ≠ j → r ≤ dist (c i) (c j) := by
  have step (i j : Fin (g+1)) (hj : j < i) : r ≤ dist (c i) (c j) := by
    obtain ⟨k,hk,e⟩ := greedy i j hj (c (Fin.last g))
    exact (last k (lt_of_lt_of_le hk (Fin.le_last _))).trans e
  intro i j hne
  rcases lt_or_gt_of_ne hne with h|h
  · rw [dist_comm]; exact step _ _ h
  exact step _ _ h

theorem farthest_first (g : ℕ) (c : Fin (g+1) → X) (centers : Fin g → X) (r R : ℝ)
    (sep : ∀ i j, i ≠ j → r ≤ dist (c i) (c j))
    (cover : ∀ x, ∃ k, dist x (centers k) ≤ R) : r ≤ 2*R := by
  choose f hf using fun i => cover (c i)
  obtain ⟨i,j,hne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hi := hf i
  rw [e] at hi
  have hj := hf j
  rw [dist_comm] at hj
  exact (sep i j hne).trans ((dist_triangle _ (centers (f j)) _).trans (by linarith))

/-- A doubling cover iterated n times, at the explicit scale D/2ⁿ.
Taking m = 2^d gives m^n = (2^n)^d balls. -/
theorem doubling_cover (m : ℕ)
    (dbl : ∀ x : X, ∀ r : ℝ, 0 < r → ∃ u : Fin m → X,
      ∀ y, dist y x ≤ r → ∃ i, dist y (u i) ≤ r/2)
    (D : ℝ) (hd : 0 < D) (o : X) (diam : ∀ y, dist y o ≤ D) (n : ℕ) :
    ∃ u : Fin (m^n) → X, ∀ y, ∃ i, dist y (u i) ≤ D/2^n := by
  induction n with
  | zero => exact ⟨fun _ => o, fun y => ⟨⟨0,by simp⟩, by simpa using diam y⟩⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    choose v hv using fun i => dbl (u i) (D/2^n) (by positivity)
    let e : Fin (m^n) × Fin m ≃ Fin (m^(n+1)) :=
      Fintype.equivOfCardEq (by simp [pow_succ])
    refine ⟨fun i => v (e.symm i).1 (e.symm i).2, fun y => ?_⟩
    obtain ⟨i,hi⟩ := hu y
    obtain ⟨j,hj⟩ := hv i y hi
    exact ⟨e (i,j), by simpa only [Equiv.symm_apply_apply, pow_succ, ← div_div] using hj⟩

theorem covering_spread (x y z : X) (D L ε Γ : ℝ) (n : ℕ)
    (hL : 0 ≤ L) (hΓ : 0 < Γ)
    (hx : dist x z ≤ D / 2^n) (hy : dist y z ≤ D / 2^n)
    (small : 4*L*(D/2^n) ≤ log Γ - 4*ε) :
    exp (2*(L*dist x y + 2*ε)) ≤ Γ := by
  have h : dist x y ≤ D/2^n + D/2^n := (dist_triangle x z y).trans
    (add_le_add hx (by rw [dist_comm]; exact hy))
  calc
    _ ≤ exp (log Γ) := exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left h hL])
    _ = _ := exp_log hΓ

theorem doubling_count (n d : ℕ) (T : ℝ) (h : 1 ≤ T)
    (minimal : n = 0 ∨ (2:ℝ)^(n-1) < T) :
    (((2^d)^n : ℕ) : ℝ) ≤ (2*T)^d := by
  push_cast
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rcases n with _|n
  · simp; linarith
  · have hh : (2:ℝ)^n < T := by simpa using minimal
    rw [pow_succ]; linarith

end Atlas.Preconditioning
