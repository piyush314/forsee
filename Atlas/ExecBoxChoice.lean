import Atlas.ExecBoxScalar

/-! The affine residual and cost comparison are shared by ellipsoid search
and heavy-row enumeration. The numeric projection always agrees with chooseQ.
The comparison is included even on equality. -/
namespace Atlas.Discrepancy.Execution
open Ellipsoid BitCost Finset
variable {I P : Type} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]

namespace Box
def residualWire (D : Data I P) (x : I → ℚ) (j : P) :=
  add (load (D.bias j)) (sumQ fun i => mul (load (x i)) (load (D.rows i j)))

def lossWire (D : Data I P) (x : I → ℚ) :=
  sumQ fun j => square (residualWire D x j)

omit [Fintype P] [LinearOrder P] in
theorem residual_val (D : Data I P) (x : I → ℚ) (j : P) :
    (residualWire D x j).val = residualQ D x j := by
  simp only [residualWire,add,load,sum_val,mul,residualQ]

theorem loss_val (D : Data I P) (x : I → ℚ) : (lossWire D x).val = costQ D x := by
  simp only [lossWire,sum_val,square,residual_val,costQ]

omit [Fintype P] [LinearOrder P] in
theorem residual_len (D : Data I P) (x : I → ℚ) (j : P) :
    (residualWire D x j).log.length = Fintype.card I * 2 + 1 := by
  have h := sum_len (fun i => mul (load (x i)) (load (D.rows i j))) 1 (fun _ => rfl)
  unfold residualWire add
  simp only [List.length_append,show ∀ q, (load q).log.length = 0 from fun _ => rfl,
    h,Nat.zero_add,List.length_cons,List.length_nil]

def lossCalls (n p : ℕ) := p*(n*2+1+1+1)
theorem loss_len (D : Data I P) (x : I → ℚ) :
    (lossWire D x).log.length = lossCalls (Fintype.card I) (Fintype.card P) := by
  apply sum_len _ (Fintype.card I * 2 + 1 + 1)
  intro j
  simp only [square,List.length_append,residual_len,List.length_cons,List.length_nil]

omit [Fintype P] [LinearOrder P] in
theorem residual_ready (D : Data I P) (x : I → ℚ) (B S : ℕ) (hd : encoded B D)
    (hx : ∀ i, sized S (x i)) (j : P) :
    Ready (residualBits (Fintype.card I) B S) (residualWire D x j) :=
  (load_ready (hd.2 j)).add (sum_ready _ fun i =>
    (load_ready (hx i)).mul (load_ready (hd.1 i j)))

theorem loss_ready (D : Data I P) (x : I → ℚ) (B S : ℕ) (hd : encoded B D)
    (hx : ∀ i, sized S (x i)) :
    Ready (costBits (Fintype.card I) (Fintype.card P) B S) (lossWire D x) :=
  sum_ready _ fun j => (residual_ready _ _ B S hd hx j).square

end Box

def chooseRun (D : Data I P) (x y : I → ℚ) : (I → ℚ) × List Op :=
  let a := Box.lossWire D x
  let b := Box.lossWire D y
  (if a.val ≤ b.val then x else y,a.log ++ b.log ++ [.le a.val b.val])

def chooseTrace (D : Data I P) (x y : I → ℚ) := (chooseRun D x y).2
def chooseLimit (n p : ℕ) := Box.lossCalls n p + Box.lossCalls n p + 1

theorem choose_run_value (D : Data I P) (x y : I → ℚ) :
    (chooseRun D x y).1 = chooseQ D x y := by
  simp only [chooseRun,Box.loss_val,chooseQ]

theorem choose_trace_len (D : Data I P) (x y : I → ℚ) :
    (chooseTrace D x y).length = chooseLimit (Fintype.card I) (Fintype.card P) := by
  simp only [chooseTrace,chooseRun,List.length_append,Box.loss_len,List.length_cons,
    List.length_nil,chooseLimit]

theorem choose_trace_le (D : Data I P) (x y : I → ℚ) :
    (chooseTrace D x y).length ≤ chooseLimit (Fintype.card I) (Fintype.card P) :=
  (choose_trace_len D x y).le

theorem choose_trace_legal (D : Data I P) (x y : I → ℚ) (B S : ℕ)
    (hd : encoded B D) (hx : ∀ i, sized S (x i)) (hy : ∀ i, sized S (y i)) :
    ∀ o ∈ chooseTrace D x y, legal (costBits (Fintype.card I) (Fintype.card P) B S + 1) o := by
  have h := Box.loss_ready D x B S hd hx
  have g := Box.loss_ready D y B S hd hy
  exact (h.2.cat g.2).cat (Box.oneLog (o := .le _ _) ⟨h.fits,g.fits⟩)

end Atlas.Discrepancy.Execution
