import Atlas.ExecPostWall

/-! Charge both endpoint comparisons when forming a mask. The reduction
loop reuses this mask for the test and the truncated list of row indices.
Cardinality is a list length in the index model. Its comparison with rank
and the computation of rank plus one are charged scalar calls. -/
namespace Atlas.Discrepancy.Execution.Post
open Ellipsoid BitCost Finset
variable {I P : Type*} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]
variable {a b B w R : ℕ}

def fracTests (x : I → ℚ) : List Op :=
  (enumeration I).flatMap fun i => [.less 0 (x i),.less (x i) 1]

theorem frac_len (x : I → ℚ) : (fracTests x).length ≤ 2*Fintype.card I := by
  rw [mul_comm,← enum_length]
  exact expansion_bound fun _ => le_rfl

theorem frac_legal {x : I → ℚ} (hx : ∀ i, sized a (x i)) (hw : a ≤ w) :
    Within w (fracTests x) := by
  refine within_expand fun i => ?_
  simp only [within_cons,within_nil,and_true,legal]
  exact ⟨⟨fits_zero _,fits_of (hx i) hw⟩,fits_of (hx i) hw,fits_one _⟩

def shiftOps (x h : I → ℚ) (t : ℚ) : List Op :=
  (enumeration I).flatMap fun i => [.times t (h i),.plus (x i) (t*h i)]

theorem shift_len (x h : I → ℚ) (t : ℚ) : (shiftOps x h t).length ≤ 2*Fintype.card I := by
  rw [mul_comm,← enum_length]
  exact expansion_bound fun _ => le_rfl

theorem shift_legal {x h : I → ℚ} (hx : Common a x) (hh : Common b h)
    (hw : a+1+b+b ≤ w) : Within w (shiftOps x h (stepQ x h)) := by
  have ht := step_width hx hh
  refine within_expand fun i => ?_
  have hs := size_mul ht (common_size hh i)
  simp only [within_cons,within_nil,and_true,legal]
  exact ⟨⟨fits_of ht (by omega),fits_of (common_size hh i) (by omega)⟩,
    fits_of (common_size hx i) (by omega),fits_of hs hw⟩

def moveRun (D : Data I P) (r : ℕ) (x : I → ℚ) : (I → ℚ) × List Op :=
  let l := ((fractionalQ x).sort (· ≤ ·)).take (r+1)
  let z := gaussRun l D
  let u := orientRun z.1
  let h := table u.1
  let t := stepRun x h
  (table (fun i => x i + t.1 * h i),
    [Op.natAdd r 1] ++ z.2 ++ u.2 ++ t.2 ++ shiftOps x h t.1)

theorem move_eq (D : Data I P) (r : ℕ) (x : I → ℚ) :
    (moveRun D r x).1 = advanceQ D r x := by
  simp only [moveRun,advanceQ,(step_spec _ _).1,(orient_spec _).1,(gauss_run_spec _ _).1]

theorem move_len (D : Data I P) (r : ℕ) (x : I → ℚ) :
    (moveRun D r x).2.length ≤ Fintype.card I * pivotCharge (Fintype.card I) (Fintype.card P) +
      9*Fintype.card I + 2 := by
  let l := ((fractionalQ x).sort (· ≤ ·)).take (r+1)
  let z := gaussRun l D
  let u := orientRun z.1
  let t := stepRun x (table u.1)
  have hl : l.length ≤ Fintype.card I := by
    rw [show l = _ from rfl,List.length_take,length_sort]
    exact (min_le_right _ _).trans (card_le_univ _)
  have hz : z.2.length ≤ Fintype.card I * pivotCharge (Fintype.card I) (Fintype.card P) :=
    (gauss_run_spec l D).2.trans (Nat.mul_le_mul_right _ hl)
  have hu : u.2.length ≤ 2*Fintype.card I + 1 := (orient_spec _).2
  have ht : t.2.length ≤ 5*Fintype.card I := (step_spec _ _).2
  have hv := shift_len x (table u.1) t.1
  change ([Op.natAdd r 1] ++ z.2 ++ u.2 ++ t.2 ++ shiftOps x (table u.1) t.1).length ≤ _
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

def moveBits (n p B R : ℕ) := n + gaussCostBits n p B + R + 1 + 2*eliminationBits n p B

theorem move_legal {D : Data I P} {r : ℕ} {x : I → ℚ} (hd : encoded B D) (hx : Common R x)
    (hr : r ≤ Fintype.card I)
    (hw : moveBits (Fintype.card I) (Fintype.card P) B R ≤ w) :
    Within w (moveRun D r x).2 := by
  let l := ((fractionalQ x).sort (· ≤ ·)).take (r+1)
  have hl : l.length ≤ Fintype.card I := by
    unfold l
    rw [List.length_take,length_sort]
    exact (min_le_right _ _).trans (card_le_univ _)
  unfold moveBits at hw
  have he : Within w [.natAdd r 1] := by
    have hp := Nat.lt_two_pow_self (n:=w+1)
    simp only [within_cons,within_nil,and_true,legal]
    omega
  have hz : Within w (gaussRun l D).2 := gauss_run_legal hd .start l hl (by omega)
  have hu : Within w (orientRun (gaussQ l D)).2 :=
    orient_legal (gauss_width hd .start l hl) (by omega)
  have hh : Common (eliminationBits (Fintype.card I) (Fintype.card P) B)
      (orientQ (gaussQ l D)) := chosen_direction (legal_pivot_width D hd) D .start x r
  have ht := step_legal (common_size hx) (common_size hh)
    (show R+1+eliminationBits (Fintype.card I) (Fintype.card P) B ≤ w by omega)
  simp only [moveRun,(gauss_run_spec _ _).1,(orient_spec _).1,(step_spec _ _).1,table_eq]
  exact (((he.append hz).append hu).append ht).append (shift_legal hx hh (by omega))

def reduceRun (D : Data I P) (r : ℕ) : ℕ → (I → ℚ) → (I → ℚ) × List Op
  | 0,x => (x,[])
  | fuel+1,x =>
    let test := fracTests x ++ [.natLe (fractionalQ x).card r]
    if r < (fractionalQ x).card then
      let z := moveRun D r x
      let next := reduceRun D r fuel (table z.1)
      (next.1,test ++ z.2 ++ next.2)
    else (x,test)

theorem reduce_run_spec (D : Data I P) (r fuel : ℕ) (x : I → ℚ) :
    (reduceRun D r fuel x).1 = reduceQ D r fuel x ∧
    (reduceRun D r fuel x).2.length ≤ fuel * reduceBudget (Fintype.card I) (Fintype.card P) := by
  induction fuel generalizing x with
  | zero => simp [reduceRun,reduceQ]
  | succ fuel ih =>
    have hm := move_len D r x
    have ht := frac_len x
    rw [reduceRun,reduceQ,Nat.succ_mul]
    dsimp only
    split
    · have h := ih (table (moveRun D r x).1)
      refine ⟨by rw [h.1,move_eq],?_⟩
      simp only [List.length_append,List.length_cons,List.length_nil]
      unfold reduceBudget at *
      omega
    · simp only [List.length_append,List.length_cons,List.length_nil]
      exact ⟨trivial,by unfold reduceBudget;omega⟩

theorem reduce_run_legal {D : Data I P} {r : ℕ} {x : I → ℚ} (hd : encoded B D)
    (hr : r ≤ Fintype.card I) (fuel : ℕ) (hx : Common a x)
    (ha : a + fuel*wallBits (Fintype.card I) (pivotBits (Fintype.card I) (Fintype.card P) B) ≤ R)
    (hw : moveBits (Fintype.card I) (Fintype.card P) B R ≤ w) :
    Within w (reduceRun D r fuel x).2 := by
  induction fuel generalizing x a with
  | zero => exact within_nil
  | succ fuel ih =>
    rw [Nat.succ_mul] at ha
    have hn : Fintype.card I ≤ w := by unfold moveBits at hw;omega
    have hR : R ≤ w := by unfold moveBits at hw;omega
    have ht := frac_legal (common_size hx) (show a ≤ w by omega)
    have he : Within w [.natLe (fractionalQ x).card r] := by
      have hp := Nat.lt_two_pow_self (n:=w+1)
      have hc := card_le_univ (fractionalQ x)
      simp only [within_cons,within_nil,and_true,legal]
      omega
    rw [reduceRun]
    dsimp only
    split
    · have hm := move_legal hd (common_mono (show a ≤ R by omega) hx) hr hw
      refine ((ht.append he).append hm).append ?_
      rw [move_eq,table_eq]
      exact ih (common_advance (legal_pivot_width D hd) D .start r hx) (by omega)
    · exact ht.append he

end Atlas.Discrepancy.Execution.Post
