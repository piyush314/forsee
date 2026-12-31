import Atlas.ExecHeavySetup

/-! Depth-first enumeration. The trace contains both descendants, the two
loss calculations, the tie-breaking comparison, and the integer addition
that combines their leaf counts. -/
namespace Atlas.Discrepancy.Execution
open Ellipsoid BitCost Finset

variable {I P : Type} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]
abbrev Leaf (I : Type) := (I → Bool) → (I → ℚ) × List Op

def branchRun (D : Data I P) (f : Leaf I) :
    List I → (I → Bool) → ((I → ℚ) × ℕ) × List Op
  | [], b =>
    let a := f b
    ((table a.1,1),a.2)
  | i::s, b =>
    let l := branchRun D f s (Function.update b i false)
    let u := branchRun D f s (Function.update b i true)
    let z := chooseRun D l.1.1 u.1.1
    ((table z.1,l.1.2+u.1.2),l.2 ++ u.2 ++ z.2 ++ [Op.natAdd l.1.2 u.1.2])

theorem branch_value (D : Data I P) (f : Leaf I) (s : List I) (b : I → Bool) :
    (branchRun D f s b).1 = branchLoop D (fun t => (f t).1) s b := by
  induction s generalizing b with
  | nil => rfl
  | cons i l ih => rw [branchRun,branchLoop];simp only [ih,choose_run_value]

theorem leaf_count (D : Data I P) (f : Leaf I) (s : List I) (b : I → Bool) :
    (branchRun D f s b).1.2 = 2^s.length := by
  induction s generalizing b with
  | nil => rfl
  | cons i l ih =>
    rw [branchRun]
    simp only [ih,List.length_cons,pow_succ,mul_two]

def nodeLimit (n p : ℕ) := chooseLimit n p + 1
def branchBits (n p B R W : ℕ) := W + (costBits n p B R + 1) + (n+1)

theorem branch_checked (D : Data I P) (f : Leaf I) (s : List I) (b : I → Bool)
    {B R C W : ℕ} (hd : encoded B D)
    (hf : ∀ t, Receipt (f t).2 C W)
    (hr : ∀ t i, sized R ((f t).1 i)) (hs : s.length ≤ Fintype.card I) :
    let n := Fintype.card I
    let p := Fintype.card P
    let r := branchRun D f s b
    r.2.length + nodeLimit n p ≤ 2^s.length*(C+nodeLimit n p) ∧
      ∀ o ∈ r.2, legal (branchBits n p B R W) o := by
  intro n p
  let w := branchBits n p B R W
  induction s generalizing b with
  | nil =>
    simp only [branchRun,List.length_nil,pow_zero,one_mul]
    exact ⟨Nat.add_le_add_right (hf b).calls _, ((hf b).widen
      (show W ≤ w by unfold w branchBits;omega)).operands⟩
  | cons i l ih =>
    rw [List.length_cons] at hs
    let sub := fun c => branchRun D f l (Function.update b i c)
    have a := ih (Function.update b i false) (by omega)
    have d := ih (Function.update b i true) (by omega)
    have v (c : Bool) (j : I) : sized R ((sub c).1.1 j) := by
      unfold sub
      rw [branch_value]
      exact branch_result_width D (fun t => (f t).1) hr l _ j
    let cmp := chooseTrace D (sub false).1.1 (sub true).1.1
    have hc : Receipt cmp (chooseLimit n p) w :=
      (Receipt.mk (choose_trace_le _ _ _)
        (choose_trace_legal D _ _ B R hd (v false) (v true))).widen
          (by dsimp [w,branchBits,n,p];omega)
    have e (c) : (sub c).1.2 < 2^w := by
      unfold sub
      rw [leaf_count]
      apply Nat.pow_lt_pow_right (by decide)
      unfold w branchBits n
      omega
    change (sub false).2.length + nodeLimit n p ≤ _ ∧ _ at a
    change (sub true).2.length + nodeLimit n p ≤ _ ∧ _ at d
    change ((sub false).2 ++ (sub true).2 ++ cmp ++
      [Op.natAdd (sub false).1.2 (sub true).1.2]).length + nodeLimit n p ≤ _ ∧ _
    constructor
    · rw [List.length_append,List.length_append,List.length_append,List.length_cons,
        List.length_nil,List.length_cons,pow_succ,mul_comm _ 2,mul_assoc,two_mul]
      apply le_trans _ (Nat.add_le_add a.1 d.1)
      have le := hc.calls
      unfold nodeLimit
      omega
    · exact List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr
        ⟨List.forall_mem_append.mpr ⟨a.2,d.2⟩,hc.operands⟩,
        List.forall_mem_cons.mpr ⟨⟨e false,e true⟩,by simp⟩⟩

theorem branch_receipt (D : Data I P) (f : Leaf I) (s : List I) (b : I → Bool)
    {B R C W : ℕ} (hd : encoded B D) (hf : ∀ t, Receipt (f t).2 C W)
    (hr : ∀ t i, sized R ((f t).1 i)) (hs : s.length ≤ Fintype.card I) :
    let n := Fintype.card I
    let p := Fintype.card P
    Receipt (branchRun D f s b).2 (2^s.length*(C+nodeLimit n p)) (branchBits n p B R W) := by
  have h := branch_checked D f s b hd hf hr hs
  exact ⟨(Nat.le_add_right _ _).trans h.1,h.2⟩

end Atlas.Discrepancy.Execution
