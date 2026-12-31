import Atlas.JacobiConvergence

/-! A certified stopping rule. The prepass computes the first successful
prefix length. The caller can use the length with the original spectralRun
or send both budgets to the original structured-proposal generator. -/
namespace Atlas.Preconditioning.Fold.Structured
open Finset Matrix
open scoped Matrix
variable {k : ℕ}

def stopAfter (M : SquareQ k) (bits : ℕ) (bound : ℚ) : ℕ → Rotation k → ℕ
  | 0,_ => 0
  | n+1,U =>
    let D := storeMatrix (compressQ M U)
    if offMass D ≤ bound then 0 else
      stopAfter M bits bound n (U.composeQ (jacobiPlane D bits)) + 1

theorem prefix_rule (M : SquareQ k) (hm : Mᵀ = M) (bits : ℕ)
    (u : ℚ) (hu : maxResidualQ M bits ≤ u) (fuel : ℕ) (U : Rotation k) :
    let n := stopAfter M bits u fuel U
    n ≤ fuel ∧
    (n = fuel ∨ offMass (compressQ M (jacobiLoop M bits n U)) ≤ u) ∧
    ∀ j < n, u < offMass (compressQ M (jacobiLoop M bits j U)) := by
  induction fuel generalizing U with
  | zero => simp [stopAfter]
  | succ fuel ih =>
    simp only [stopAfter,storeMatrix_eq]
    split
    · next h => simp [jacobiLoop,h]
    next h =>
      have ht := lt_of_not_ge h
      have hp := hu.trans_lt ht
      have hne := ne_of_gt ((residual_nonnegative M bits).trans_lt hp)
      let V := U.composeQ (jacobiPlane (compressQ M U) bits)
      have e (j : ℕ) : jacobiLoop M bits (j+1) U = jacobiLoop M bits j V := by
        rw [jacobiLoop]
        simp only [storeMatrix_eq,if_neg hne,if_pos (one_plane_rate M hm bits U hp).2,V]
      obtain ⟨hn,hs,he⟩ := ih V
      refine ⟨Nat.succ_le_succ hn,?_,?_⟩
      · rw [e]
        exact hs.imp (congrArg Nat.succ) id
      intro j hj
      cases j with
      | zero => exact ht
      | succ j => rw [e];exact he j (Nat.lt_of_succ_lt_succ hj)

def usedPlanes (M : SquareQ k) (ε : ℚ) :=
  stopAfter M (precisionBudget M ε) (ε^2) (rotationBudget M ε) (Rotation.identity k)

theorem spectral_off (M : SquareQ k) (t bits fuel : ℕ) :
    (spectralRun M t bits fuel).residualSq =
      offMass (compressQ M (jacobiLoop M bits fuel (Rotation.identity k))) := by
  simp only [spectralRun,orderedFrame,storeMatrix_eq,compress_reorder,
    off_permutation _ _ (descending_bijective _)]

theorem first_success (M : SquareQ k) (hm : Mᵀ = M) (t : ℕ) {ε : ℚ} (he : 0 < ε) :
    let b := precisionBudget M ε
    let f := usedPlanes M ε
    f ≤ rotationBudget M ε ∧ (spectralRun M t b f).residualSq ≤ ε^2 ∧
    ∀ j < f, ε^2 < (spectralRun M t b j).residualSq := by
  intro b f
  obtain ⟨h1,h2,h3⟩ := prefix_rule M hm b (ε^2) (precision_accuracy M he le_rfl)
    (rotationBudget M ε) (Rotation.identity k)
  refine ⟨h1,?_,fun j hj => (h3 j hj).trans_eq (spectral_off M t b j).symm⟩
  rcases h2 with eq|hs
  · exact spectral_accuracy M hm t he le_rfl eq.ge
  rw [spectral_off]
  exact hs

/-- Reject nonpositive tolerances and nonsymmetric inputs. A successful
run returns the sorted frame, residual, diagonal and energy statistics. -/
def solveTolerance (M : SquareQ k) (t : ℕ) (ε : ℚ) : Option (SpectrumQ k) :=
  if 0 < ε ∧ Mᵀ = M then
    some (spectralRun M t (precisionBudget M ε) (usedPlanes M ε))
  else none

theorem solve_domain (M : SquareQ k) (t : ℕ) (ε : ℚ) :
    (solveTolerance M t ε).isSome ↔ 0 < ε ∧ Mᵀ = M := by
  unfold solveTolerance
  split <;> simp [*]

def SpectrumQ.accurate (s : SpectrumQ k) (M : SquareQ k) (ε : ℚ) : Prop :=
  Antitone s.diagonal ∧ s.residualSq ≤ ε^2 ∧
  (∑ i, ∑ j, ((M*s.basis.mat) i j - s.basis.mat i j * s.diagonal j)^2) = s.residualSq ∧
  ∀ (h : (castR M).IsHermitian) i, |ranked h i - (s.diagonal i : ℝ)| ≤ (ε:ℝ)

theorem spectral_accurate (M : SquareQ k) (t bits fuel : ℕ) {ε : ℚ} (he : 0 < ε)
    (hr : (spectralRun M t bits fuel).residualSq ≤ ε^2) :
    (spectralRun M t bits fuel).accurate M ε := by
  refine ⟨?_,hr,frame_residual M t bits fuel,?_⟩
  · simp only [spectralRun,storeMatrix_eq,materialize_eq]
    exact (ordered_frame _ _ _).1
  intro h i
  apply abs_le_of_sq_le_sq _ (Rat.cast_pos.mpr he).le
  simp only [spectralRun,storeMatrix_eq,materialize_eq] at hr ⊢
  exact (compression_error M h _ (ordered_frame _ _ _).1 i).trans
    (by exact_mod_cast hr)

theorem solve_tolerance_spec (M : SquareQ k) (t : ℕ) (ε : ℚ) (s : SpectrumQ k)
    (hs : solveTolerance M t ε = some s) : 0 < ε ∧ Mᵀ = M ∧ s.accurate M ε := by
  unfold solveTolerance at hs
  split at hs
  · next h =>
    obtain rfl := Option.some.inj hs
    exact ⟨h.1,h.2,spectral_accurate M t _ _ h.1 (first_success M h.2 t h.1).2.1⟩
  contradiction

end Atlas.Preconditioning.Fold.Structured
