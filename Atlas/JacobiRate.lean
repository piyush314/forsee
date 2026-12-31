import Atlas.JacobiEnergy

/-! A rate for the existing jacobiLoop. Precision controls the floor, and
the plane budget controls the exponential transient above that floor. -/
namespace Atlas.Preconditioning.Fold.Structured
open Finset Matrix
open scoped Matrix
variable {k : ℕ}

def cellsQ (k : ℕ) : ℚ := ((k+1)^2 : ℕ)

def decayQ (k : ℕ) : ℚ := 1 - 1/cellsQ k

def maxResidualQ (M : SquareQ k) (bits : ℕ) : ℚ :=
  2*cellsQ k*(16*(frobMass M+1)/2^bits)^2

theorem cells_one (k : ℕ) : 1 ≤ cellsQ k := by
  unfold cellsQ
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity : (k+1)^2 ≠ 0)

theorem decay_range (k : ℕ) : 0 ≤ decayQ k ∧ decayQ k < 1 := by
  have h := cells_one k
  have h' : 0 < cellsQ k := zero_lt_one.trans_le h
  unfold decayQ
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ h').mpr ?_),sub_lt_self _ (by positivity)⟩
  rwa [one_mul]

theorem residual_nonnegative (M : SquareQ k) (bits : ℕ) : 0 ≤ maxResidualQ M bits := by
  unfold maxResidualQ cellsQ
  positivity

theorem axis_distinct (M : SquareQ k) (hm : 0 < offMass M) :
    (maxAxis M).1 ≠ (maxAxis M).2 := by
  let val := fun i j => if i = j then 0 else -|M i j|
  let best := materialize fun i => firstMin (val i)
  let a := firstMin fun i => val i (best i)
  intro he
  change a = best a at he
  apply (not_le.mpr hm)
  refine sum_nonpos fun i _ => sum_nonpos fun j _ => ?_
  split
  · exact le_rfl
  next hne =>
    have h1 : val a (best a) ≤ val i (best i) := first_min (fun l => val l (best l)) i
    have h2 : val i (best i) ≤ val i j := by rw [show best = _ from materialize_eq _];exact first_min _ _
    have h := h1.trans h2
    simp only [val,if_pos he,if_neg hne] at h
    have hz : M i j = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
    rw [hz];norm_num

theorem axis_mass (M : SquareQ k) :
    offMass M ≤ cellsQ k*M (maxAxis M).1 (maxAxis M).2^2 := by
  let b := M (maxAxis M).1 (maxAxis M).2
  calc
    _ ≤ ∑ _i : Fin (k+1), ∑ _j : Fin (k+1), b^2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      split
      · exact sq_nonneg _
      next hne => exact sq_le_sq.mpr (max_axis M i j hne)
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,cellsQ,Nat.cast_pow,b]
      ring

theorem pivot_residual (M : SquareQ k) (hm : Mᵀ = M)
    {i j : Fin (k+1)} (h : i ≠ j) (bits : ℕ) :
    let t := bisectQ (offPolynomial (M i i) (M i j) (M j j)) bits 0 1
    |compressQ M (planeQ i j t) i j| ≤ 16*(frobMass M+1)/2^bits := by
  intro t
  rw [pivot_value M hm h t,abs_div,(show |(1+t^2)^2| = (1+t^2)^2 from abs_of_nonneg (sq_nonneg _))]
  have hd : 1 ≤ (1+t^2)^2 := one_le_pow₀ (by nlinarith [sq_nonneg t])
  exact (div_le_self (abs_nonneg _) hd).trans
    (off_bisect (entry_bound M i i) (entry_bound M i j) (entry_bound M j j) bits)

theorem decrease_arithmetic {s v r L : ℚ} (hs : s ≤ cellsQ k*v)
    (hr : r ≤ L) (hl : 2*cellsQ k*L < s) :
    s-2*(v-r) ≤ decayQ k*s := by
  have hc := zero_lt_one.trans_le (cells_one k)
  have hb := mul_le_mul_of_nonneg_left hr hc.le
  unfold decayQ
  rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
  have ht : s/cellsQ k ≤ 2*(v-r) := by
    rw [div_le_iff₀ hc]
    linarith
  linarith

theorem jacobi_contract (M : SquareQ k) (hm : Mᵀ = M)
    (bits : ℕ) (hs : maxResidualQ M bits < offMass M) :
    offMass (compressQ M (jacobiPlane M bits)) ≤ decayQ k * offMass M := by
  have hpos := (residual_nonnegative M bits).trans_lt hs
  have h := axis_distinct M hpos
  have hb : M (maxAxis M).1 (maxAxis M).2 ≠ 0 := by
    intro z
    have hw := axis_mass M
    rw [z] at hw
    norm_num at hw
    exact not_lt.mpr hw hpos
  let t := bisectQ (offPolynomial (M (maxAxis M).1 (maxAxis M).1)
    (M (maxAxis M).1 (maxAxis M).2) (M (maxAxis M).2 (maxAxis M).2)) bits 0 1
  have he : jacobiPlane M bits = planeQ (maxAxis M).1 (maxAxis M).2 t := by
    simp only [jacobiPlane,if_neg (not_or.mpr ⟨hb,h⟩),t]
  rw [he,pivot_decrease M hm h t]
  exact decrease_arithmetic (axis_mass M)
    (sq_le_sq.mpr ((pivot_residual M hm h bits).trans (le_abs_self _))) hs

theorem one_plane_rate (M : SquareQ k) (hm : Mᵀ = M)
    (bits : ℕ) (U : Rotation k) (hs : maxResidualQ M bits < offMass (compressQ M U)) :
    let V := U.composeQ (jacobiPlane (compressQ M U) bits)
    offMass (compressQ M V) ≤ decayQ k * offMass (compressQ M U) ∧
    offMass (compressQ M V) < offMass (compressQ M U) := by
  have hs' : maxResidualQ (compressQ M U) bits < offMass (compressQ M U) := by
    simpa only [maxResidualQ,compress_frob] using hs
  have h := jacobi_contract _ (compress_symmetric hm U) bits hs'
  intro V
  unfold V
  rw [compress_compose]
  exact ⟨h,h.trans_lt (mul_lt_of_lt_one_left ((residual_nonnegative M bits).trans_lt hs)
    (decay_range k).2)⟩

theorem loop_rate (M : SquareQ k) (hm : Mᵀ = M)
    (bits fuel : ℕ) (U : Rotation k) :
    offMass (compressQ M (jacobiLoop M bits fuel U)) ≤
    max (maxResidualQ M bits) (decayQ k ^ fuel * offMass (compressQ M U)) := by
  induction fuel generalizing U with
  | zero => simpa only [jacobiLoop,pow_zero,one_mul] using
      le_max_right (maxResidualQ M bits) (offMass (compressQ M U))
  | succ fuel ih =>
    rcases le_or_gt (offMass (compressQ M U)) (maxResidualQ M bits) with h|h
    · exact (jacobi_nonincrease M bits _ U).trans (le_max_of_le_left h)
    obtain ⟨h1,h2⟩ := one_plane_rate M hm bits U h
    rw [jacobiLoop]
    simp only [storeMatrix_eq,if_neg (ne_of_gt ((residual_nonnegative M bits).trans_lt h)),if_pos h2]
    refine (ih _).trans (max_le_max le_rfl ?_)
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (pow_nonneg (decay_range k).1 _)

/-- Two independent budgets. For fixed precision this is a convergence
estimate down to a floor. Increasing both budgets drives the bound to zero. -/
theorem spectral_rate (M : SquareQ k) (hm : Mᵀ = M) (t bits fuel : ℕ) :
    (spectralRun M t bits fuel).residualSq ≤
      max (maxResidualQ M bits) (decayQ k ^ fuel * offMass M) := by
  simp only [spectralRun,orderedFrame,storeMatrix_eq,compress_reorder,
    off_permutation _ _ (descending_bijective _)]
  have h := loop_rate M hm bits fuel (Rotation.identity k)
  simpa only [compress_eq,Rotation.identity,transpose_one,Matrix.one_mul,Matrix.mul_one] using h

end Atlas.Preconditioning.Fold.Structured
