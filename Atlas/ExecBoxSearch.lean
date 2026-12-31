import Atlas.ExecBoxSetup
import Atlas.ExecBoxOracle

/-! Execute the rational search, collecting only calls from the visited
iterations. The feasibility/gap branch terminates without an update. -/
namespace Atlas.Discrepancy.Execution.Box
open Ellipsoid BitCost
variable {I P : Type} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]

def searchRun (D : Data I P) (η : ℚ) :
    ℕ → ℕ → State I → (I → ℚ) → (I → ℚ) × List Op
  | 0,_,_,best => (best,[])
  | fuel+1,k,s,best =>
    let u := oracleRun D η s.center best
    let g := table u.1.1
    let b := table u.1.2.1
    if u.1.2.2 then (b,u.2) else
      let z := advanceRun k s g
      let r := searchRun D η fuel (k+1) z.1 b
      (r.1,u.2 ++ z.2 ++ r.2)

def stepCalls (n p T : ℕ) := oracleCalls n p + advanceCalls n T

theorem search_val (D : Data I P) (η : ℚ) (fuel k : ℕ) (s : State I) (best : I → ℚ) :
    (searchRun D η fuel k s best).1 = search D η fuel k s best := by
  induction fuel generalizing k s best with
  | zero => rfl
  | succ fuel ih =>
    rw [searchRun,search]
    simp only [oracle_val,table_eq,Bool.and_eq_true,decide_eq_true_eq,advance_run_value]
    split
    · rfl
    · exact ih _ _ _

theorem search_calls (D : Data I P) (η : ℚ) (fuel k T : ℕ)
    (s : State I) (best : I → ℚ) (ht : fuel+k ≤ T) :
    (searchRun D η fuel k s best).2.length ≤
      fuel * stepCalls (Fintype.card I) (Fintype.card P) T := by
  induction fuel generalizing k s best with
  | zero => simp [searchRun]
  | succ fuel ih =>
    have hu := oracle_len D η s.center best
    rw [searchRun,Nat.succ_mul,add_comm (fuel*_)]
    dsimp only
    split
    · exact (hu.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    · dsimp only
      rw [List.length_append,List.length_append,advance_run_len]
      apply Nat.add_le_add _ (ih (k+1) _ _ (by omega))
      apply Nat.add_le_add hu
      unfold advanceCalls
      omega

def stepSize (n p T B A : ℕ) :=
  let S := stateBits n T
  oracleSize n p B S A + advanceSize n T S (cutBits n p B S)

theorem search_safe [Nonempty I] (D : Data I P) (η : ℚ) (B A T fuel k : ℕ)
    (s : State I) (best : I → ℚ) (hd : encoded B D) (ha : sized A η) (he : 0 < η)
    (ht : fuel+k ≤ T) (hs : boundedState s k)
    (hb : ∀ i, sized (stateBits (Fintype.card I) T) (best i)) :
    SizedLog (stepSize (Fintype.card I) (Fintype.card P) T B A)
      (searchRun D η fuel k s best).2 := by
  induction fuel generalizing k s best with
  | zero => exact emptyLog _
  | succ fuel ih =>
    let n := Fintype.card I
    let p := Fintype.card P
    let S := stateBits n T
    let G := cutBits n p B S
    have hmon : stateBits n k ≤ S := by unfold S stateBits;omega
    obtain ⟨hc,hQ⟩ := state_size s k hs
    have hx (i) := sized_mono hmon (hc i)
    have hm (i j) := sized_mono hmon (hQ i j)
    have hu := oracle_safe D η s.center best B S A hd ha hx hb
    have hz := advance_safe k T S G s _ (by omega) hx hm (size_cut D s.center B S hd hx)
    rw [searchRun]
    simp only [oracle_val,Bool.and_eq_true,decide_eq_true_eq,table_eq,advance_run_value]
    split
    · exact hu.raise (Nat.le_add_right _ _)
    · next e =>
      refine (hu.grow hz).cat (ih (k+1) _ _ (by omega)
        (bounded_next s k hs _ (cut_nonzero D _ η he e)) ?_)
      intro i
      unfold chooseQ
      split
      · unfold candidateQ
        split
        · exact hx i
        · exact zero_size _
      exact hb i

end Atlas.Discrepancy.Execution.Box
