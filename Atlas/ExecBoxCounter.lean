import Atlas.ExecBox
import Atlas.ExecGates

/-! Reconcile the older abstract scalar counter with the trace. The
comparison follows the same branch on every pass. In particular it charges
no grid operations after the stopping certificate. -/
namespace Atlas.Discrepancy.Execution
open Ellipsoid BitCost

namespace Box

theorem setup_slack (n p : ℕ) :
    boxSetupWork n p = setupCalls n p + 1 + 5 := by
  unfold boxSetupWork setupCalls
  ring

theorem oracle_slack (n p : ℕ) :
    boxOracleWork n p = oracleCalls n p + 4*n := by
  unfold boxOracleWork oracleCalls cutCalls gradientCalls chooseLimit lossCalls
  ring

theorem advance_slack (n k : ℕ) :
    boxUpdateWork n k = advanceCalls n k + (5*n*n+3*n+3) := by
  unfold boxUpdateWork advanceCalls
  ring

theorem box_slack (n p T : ℕ) :
    boxWork n p T = boxLimit n p T + (5 + T*(5*n*n+7*n+3)) := by
  unfold boxWork boxLimit stepCalls
  rw [setup_slack,oracle_slack,advance_slack]
  ring

variable {I P : Type} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]

theorem search_metered (D : Data I P) (η : ℚ) (fuel k : ℕ) (s : State I) (best : I → ℚ) :
    (searchRun D η fuel k s best).2.length ≤ (searchMeasured D η fuel k s best).2 := by
  induction fuel generalizing k s best with
  | zero => exact le_rfl
  | succ fuel ih =>
    rw [searchRun,searchMeasured]
    simp only [oracle_val,table_eq,Bool.and_eq_true,decide_eq_true_eq,advance_run_value,
      oracle_slack,advance_slack]
    have h := (oracle_len D η s.center best).trans (Nat.le_add_right _ (4*Fintype.card I))
    split
    · exact h
    · dsimp only
      rw [List.length_append,List.length_append,advance_run_len]
      exact Nat.add_le_add (Nat.add_le_add h (Nat.le_add_right _ _)) (ih _ _ _)

theorem from_metered (D : Data I P) (η : ℚ) (a : Unit → ℕ × List Op)
    (hl : (a ()).2.length = setupCalls (Fintype.card I) (Fintype.card P)) :
    (boxRunFrom D η a).2.length ≤ (boxMeasuredCore D η (a ()).1).2 := by
  simp only [boxRunFrom,boxMeasuredCore,Nat.le_zero,setup_slack]
  split
  · dsimp only [List.length_cons,List.length_nil]
    omega
  · dsimp only
    rw [List.length_cons,List.length_append,hl]
    have h := search_metered D η (a ()).1 0 (initial I) 0
    omega

end Box

variable {I P : Type} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]

theorem box_run_metered (D : Data I P) (η : ℚ) :
    (boxRun D η).2.length ≤ (boxMeasured D η).2 :=
  (Box.from_metered D η (fun _ => Box.startRun D η) (Box.start_len D η)).trans_eq
    (congrArg (fun k => (boxMeasuredCore D η k).2) (Box.start_val D η))

/-- The narrower gate network can be priced directly from the legacy
solver counter for every encoded input. -/
theorem box_billed (D : Data I P) (η : ℚ) (B E A : ℕ) (hd : encoded B D)
    (ha : sized A η) (he : 0 < η) (hp : 1/η ≤ 2^E) :
    let n := Fintype.card I
    let p := Fintype.card P
    Billed (boxRun D η).2 (boxMeasured D η).2 (boxWidth n p (limit n p B E) B A) :=
  Receipt.bill ⟨box_run_metered D η,box_run_legal D η _ B A hd ha he
    (iteration_polynomial D η B E hd he hp)⟩

end Atlas.Discrepancy.Execution
