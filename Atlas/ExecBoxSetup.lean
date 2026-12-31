import Atlas.ExecBoxChoice

/-! Setup logs the absolute-value cap, precision and iteration calculation.
The diagonal initial matrix uses only the natural dimension and zero as
entries. Constants, index manipulation and register copies are free. -/
namespace Atlas.Discrepancy.Execution.Box
open Ellipsoid BitCost Finset
variable {I P : Type} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]

def capWire (D : Data I P) :=
  sumQ fun j => square (add (absolute (load (D.bias j)))
    (sumQ fun i => absolute (load (D.rows i j))))

theorem cap_val (D : Data I P) : (capWire D).val = capQ D := by
  simp only [capWire,sum_val,square,add,absolute,load,capQ]

theorem cap_len (D : Data I P) :
    (capWire D).log.length = Fintype.card P * (1 + Fintype.card I * 2 + 1 + 1 + 1) := by
  apply sum_len _ (1 + Fintype.card I * 2 + 1 + 1)
  intro j
  have h := sum_len (fun i => absolute (load (D.rows i j))) 1 (fun _ => rfl)
  simp only [square,add,List.length_append,h,List.length_cons,List.length_nil]
  rfl

theorem cap_ready (D : Data I P) (B : ℕ) (hd : encoded B D) :
    Ready (capBits (Fintype.card I) (Fintype.card P) B) (capWire D) := by
  unfold capBits costBits residualBits
  rw [Nat.zero_add]
  exact sum_ready _ fun j => ((load_ready (hd.2 j)).absolute.add
    (sum_ready _ fun i => (load_ready (hd.1 i j)).absolute)).square

def budgetRun (n b : ℕ) : ℕ × List Op :=
  let z := n*n
  let a := 8192*z
  let r := 2*b
  let v := n+r
  let w := v+3
  (a*w,[.natMul n n,.natMul 8192 z,.natMul 2 b,.natAdd n r,.natAdd v 3,.natMul a w])

theorem budget_val (n b : ℕ) : (budgetRun n b).1 = iterationBudget n b := by
  simp only [budgetRun,iterationBudget,sq]

def startRun (D : Data I P) (η : ℚ) : ℕ × List Op :=
  let r := div (capWire D) (load η)
  let c := ⌈r.val⌉₊
  let q := c.log2
  let b := q+1
  let bgt := budgetRun (Fintype.card I) b
  (bgt.1,r.log ++ [.ceilNat r.val,.natLog c,.natAdd q 1] ++ bgt.2)

def setupCalls (n p : ℕ) := p * (1+n*2+1+1+1) + 1 + 3 + 6
def setupSize (n p T B A : ℕ) := capBits n p B + A + 8192 + n + n*n + 8192*(n*n) + T

theorem start_val (D : Data I P) (η : ℚ) :
    (startRun D η).1 = iterationBudget (Fintype.card I) (precisionBits D η) := by
  simp only [startRun,budget_val,div,load,cap_val,precisionBits]

theorem start_len (D : Data I P) (η : ℚ) :
    (startRun D η).2.length = setupCalls (Fintype.card I) (Fintype.card P) := by
  simp only [startRun,budgetRun,div,load,cap_len,List.length_append,List.length_cons,
    List.length_nil,Nat.add_zero,setupCalls]

theorem budget_safe (n b W : ℕ) (hn : 0 < n)
    (hw : 8192+n+n*n+8192*(n*n)+iterationBudget n b ≤ W) :
    SizedLog W (budgetRun n b).2 := by
  have h : n+2*b+3 ≤ iterationBudget n b :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have h' (x : ℕ) (hx : x ≤ W) : x < 2^(W+1) :=
    hx.trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp only [budgetRun,SizedLog,List.mem_cons,List.not_mem_nil,or_false]
  intro o ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [legal] <;> constructor <;> apply h' <;> omega

theorem start_safe (D : Data I P) (η : ℚ) (T B A : ℕ) (hn : 0 < Fintype.card I)
    (hd : encoded B D) (ha : sized A η)
    (ht : iterationBudget (Fintype.card I) (precisionBits D η) ≤ T) :
    SizedLog (setupSize (Fintype.card I) (Fintype.card P) T B A) (startRun D η).2 := by
  let n := Fintype.card I
  let p := Fintype.card P
  let W := setupSize n p T B A
  let r := div (capWire D) (load η)
  have rEq : r.val = capQ D / η := by simp only [r,div,load,cap_val]
  have h : Ready W r := ((cap_ready D B hd).div (load_ready ha)).raise
    (by unfold W setupSize p n;omega)
  have hc : ⌈r.val⌉₊ < 2^(W+1) := by
    apply mag_fits
    apply Nat.ceil_le.mpr
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (le_abs_self _).trans (size_abs _ _ h.1)
  have hg : SizedLog W [.ceilNat r.val,.natLog ⌈r.val⌉₊,.natAdd ⌈r.val⌉₊.log2 1] := by
    have hp : 1 < (2:ℕ)^(W+1) := by exact one_lt_pow₀ (by decide) (by omega)
    exact (((emptyLog W).cons (o := .natAdd _ _) ⟨(Nat.log2_le_self _).trans_lt hc,hp⟩).cons
      (o := .natLog _) hc).cons (o := .ceilNat _) h.fits
  have hc' : ⌈r.val⌉₊.log2+1 = precisionBits D η := by rw [rEq];rfl
  refine (h.2.cat hg).cat ?_
  apply budget_safe _ _ _ hn
  rw [hc']
  unfold W setupSize n
  omega

end Atlas.Discrepancy.Execution.Box
