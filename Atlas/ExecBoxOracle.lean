import Atlas.ExecBoxChoice
import Atlas.ExecBoxGrid

/-! The oracle computes one feasibility mask and uses it for the candidate,
the cut and the stopping test. Both boundary signs and both feasibility
comparisons are evaluated per coordinate. The dual gap is always computed. -/
namespace Atlas.Discrepancy.Execution.Box
open Ellipsoid BitCost Finset
variable {I P : Type} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]

def feasibleRun (x : I → ℚ) : Bool × List Op :=
  let a := fun i => decide (0 ≤ x i)
  let b := fun i => decide (x i ≤ 1)
  (decide (∀ i, a i = true ∧ b i = true), emit fun i => [.le 0 (x i),.le (x i) 1])

theorem feasible_val (x : I → ℚ) : (feasibleRun x).1 = feasibleQ x := by
  apply Bool.eq_iff_iff.mpr
  simp [feasibleRun,feasibleQ]

def gradientWire (D : Data I P) (x : I → ℚ) (i : I) :=
  sumQ fun j => mul (mul (load 2) (residualWire D x j)) (load (D.rows i j))

def boundaryWire (x : I → ℚ) (i : I) : WireQ :=
  let a := decide (x i < 0)
  let b := decide (1 < x i)
  ⟨if a then -1 else if b then 1 else 0,[.less (x i) 0,.less 1 (x i)]⟩

def cutRun (D : Data I P) (x : I → ℚ) (ok : Bool) :=
  if ok then bundle (gradientWire D x) else bundle (boundaryWire x)

def gapWire (x g : I → ℚ) :=
  sumQ fun i => sub (mul (load (g i)) (load (x i))) (below (load (g i)))

def oracleRun (D : Data I P) (η : ℚ) (x best : I → ℚ) :
    ((I → ℚ) × (I → ℚ) × Bool) × List Op :=
  let checks := feasibleRun x
  let g := cutRun D x checks.1
  let y := chooseRun D (if checks.1 then x else 0) best
  let gap := gapWire x g.1
  ((g.1,y.1,checks.1 && decide (gap.val ≤ η)), checks.2 ++ g.2 ++ y.2 ++ gap.log ++ [.le gap.val η])

theorem cut_val (D : Data I P) (x : I → ℚ) :
    (cutRun D x (feasibleQ x)).1 = cutQ D x := by
  unfold cutRun cutQ
  split
  · simp only [bundle,table_eq,gradientWire,sum_val,mul,load,residual_val,gradientQ]
    rfl
  · simp only [bundle,table_eq,boundaryWire,decide_eq_true_eq,boundaryQ]
    rfl

theorem gap_val (x g : I → ℚ) : (gapWire x g).val = gapQ x g := by
  simp only [gapWire,sum_val,gapQ,sub,mul,load,below]

theorem oracle_val (D : Data I P) (η : ℚ) (x best : I → ℚ) :
    (oracleRun D η x best).1 = (cutQ D x, chooseQ D (candidateQ x) best,
      feasibleQ x && decide (gapQ x (cutQ D x) ≤ η)) := by
  simp only [oracleRun,feasible_val,cut_val,choose_run_value,gap_val,candidateQ]

def gradientCalls (n p : ℕ) := p*((n*2+1+1)+1+1)
def cutCalls (n p : ℕ) := n*gradientCalls n p + n*2
def oracleCalls (n p : ℕ) := n*2 + cutCalls n p + chooseLimit n p + n*4 + 1

theorem gradient_len (D : Data I P) (x : I → ℚ) (i : I) :
    (gradientWire D x i).log.length = gradientCalls (Fintype.card I) (Fintype.card P) := by
  apply sum_len _ (Fintype.card I * 2 + 1 + 1 + 1)
  intro j
  simp only [mul,List.length_append,List.length_cons,List.length_nil,
    show ∀ x, (load x).log.length = 0 from fun _ => rfl,Nat.add_zero,Nat.zero_add,residual_len]

theorem cut_len (D : Data I P) (x : I → ℚ) (b : Bool) :
    (cutRun D x b).2.length ≤ cutCalls (Fintype.card I) (Fintype.card P) := by
  unfold cutRun cutCalls
  split
  · rw [bundle_len _ _ (gradient_len D x)]
    exact Nat.le_add_right _ _
  · rw [bundle_len _ 2 (fun _ => rfl)]
    exact Nat.le_add_left _ _

theorem gap_len (x g : I → ℚ) : (gapWire x g).log.length = Fintype.card I * 4 :=
  sum_len _ 3 (fun _ => rfl)

theorem feasible_len (x : I → ℚ) : (feasibleRun x).2.length = Fintype.card I*2 :=
  emit_len _ 2 (fun _ => rfl)

theorem oracle_len (D : Data I P) (η : ℚ) (x best : I → ℚ) :
    (oracleRun D η x best).2.length ≤ oracleCalls (Fintype.card I) (Fintype.card P) := by
  have ch := choose_trace_len D (if (feasibleRun x).1 then x else 0) best
  unfold chooseTrace at ch
  simp only [oracleRun,List.length_append,List.length_cons,List.length_nil,
    feasible_len,gap_len,oracleCalls,ch]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (cut_len D x _) _) _) _) _

theorem feasible_safe (x : I → ℚ) (S : ℕ) (hx : ∀ i, sized S (x i)) :
    SizedLog S (feasibleRun x).2 := by
  apply emit_safe
  intro i
  exact ((emptyLog S).cons (o := .le _ _) ⟨guard_bit (hx i),
    guard_bit (sized_mono (Nat.zero_le S) size_one)⟩).cons
      (o := .le _ _) ⟨guard_bit (zero_size S),guard_bit (hx i)⟩

theorem cut_safe (D : Data I P) (x : I → ℚ) (b : Bool) (B S : ℕ) (hd : encoded B D)
    (hx : ∀ i, sized S (x i)) :
    SizedLog (cutBits (Fintype.card I) (Fintype.card P) B S + S) (cutRun D x b).2 := by
  let G := cutBits (Fintype.card I) (Fintype.card P) B S
  unfold cutRun
  split
  · have h (i : I) : Ready G (gradientWire D x i) :=
      sum_ready _ fun j => ((load_ready size_two).mul (residual_ready D x B S hd hx j)).mul
        (load_ready (hd.1 i j))
    exact (bundle_safe _ _ h).2.raise (Nat.le_add_right _ _)
  · simp only [bundle,table_eq]
    apply SizedLog.raise _ (Nat.le_add_left S G)
    apply emit_safe
    intro i
    exact ((emptyLog S).cons (o := .less _ _) ⟨guard_bit (sized_mono (Nat.zero_le S) size_one),
      guard_bit (hx i)⟩).cons (o := .less _ _) ⟨guard_bit (hx i),guard_bit (zero_size S)⟩

def gapSize (n S G : ℕ) := n*(G+S+G+1+1)
theorem gap_ready (x g : I → ℚ) (S G : ℕ) (hx : ∀ i, sized S (x i))
    (hg : ∀ i, sized G (g i)) : Ready (gapSize (Fintype.card I) S G) (gapWire x g) :=
  sum_ready _ fun i =>
    ((load_ready (hg i)).mul (load_ready (hx i))).sub (load_ready (hg i)).below

def oracleSize (n p B S A : ℕ) :=
  let G := cutBits n p B S
  S + (G+S) + costBits n p B S + gapSize n S G + (gapSize n S G + A)

theorem oracle_safe (D : Data I P) (η : ℚ) (x best : I → ℚ) (B S A : ℕ)
    (hd : encoded B D) (ha : sized A η) (hx : ∀ i, sized S (x i))
    (hb : ∀ i, sized S (best i)) :
    SizedLog (oracleSize (Fintype.card I) (Fintype.card P) B S A) (oracleRun D η x best).2 := by
  let n := Fintype.card I
  let p := Fintype.card P
  let G := cutBits n p B S
  let u := gapSize n S G
  have hc : ∀ i, sized S (candidateQ x i) := by
    intro i
    unfold candidateQ
    split
    · exact hx i
    · exact zero_size S
  have ht : SizedLog (costBits n p B S) (chooseTrace D (candidateQ x) best) :=
    choose_trace_legal D _ _ B S hd hc hb
  have hg := gap_ready x _ S G hx (size_cut D x B S hd hx)
  have he : legal (u+A+1) (.le (gapWire x (cutQ D x)).val η) :=
    ⟨(hg.raise (Nat.le_add_right u A)).fits,guard_bit (sized_mono (Nat.le_add_left A u) ha)⟩
  simp only [oracleRun,feasible_val,cut_val]
  exact ((((feasible_safe x S hx).grow (cut_safe D x _ B S hd hx)).grow ht).grow hg.2).grow
    (oneLog he)

end Atlas.Discrepancy.Execution.Box
