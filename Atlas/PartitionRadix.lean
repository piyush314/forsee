import Atlas.SATBase

/-! Base-16 packing for the digit constraints of a PARTITION instance.
Digits are little-endian. Even if twice a selected sum reaches 16, it
cannot wrap to the total digit: that total is at least the selected sum. -/
namespace Atlas.Discrepancy.BitModel

def digits (l : List ℕ) := l.foldr (fun a b => a + 16*b) 0

theorem digits_cons (a : ℕ) (l : List ℕ) :
    digits (a::l) = a + 16 * digits l := rfl

theorem digits_pos {l : List ℕ} (h : ∃ a ∈ l, 0 < a) : 0 < digits l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [digits_cons]
    obtain ⟨a,ha,hp⟩ := h
    rcases List.mem_cons.mp ha with rfl | e
    · omega
    have := ih ⟨a,e,hp⟩
    omega

theorem digits_width (z : ℕ) (ys : List ℕ) :
    width (ys.foldr (fun a b => a + 16*b) z) ≤ 6 * width (z,ys) := by
  induction ys with
  | nil => simp only [List.foldr_nil,width_pair,width_nil];omega
  | cons x xs ih =>
    let b := xs.foldr (fun a b => a + 16*b) z
    have h1 := size_add x (16*b)
    have h2 := size_mul 16 b
    have h3 : Nat.size 16 ≤ 5 := Nat.size_le.mpr (by decide)
    simp only [width_pair,width_num] at ih
    rw [List.foldr_cons,width_num,width_pair,width_cons,width_num x,width_num z]
    unfold b at h1 h2
    omega

theorem digits_fast : Fast digits := by
  have step : Fast (fun p : ℕ × ℕ => p.2 + 16*p.1) :=
    (Fast.prim .snd).add ((Fast.fixed 16).mul (.prim .fst))
  exact ((Fast.fixed 0).zipOut (.prim .copy)).thenDo
    (step.scanList ((Poly.const 6).times .var) digits_width)

theorem digits_split {A B : Type} (rows : List A) (cols : List B)
    (w : A → B → ℕ) (c : B) :
    (rows.map fun r => digits ((c::cols).map (w r))).sum =
      (rows.map fun r => w r c).sum + 16*(rows.map fun r => digits (cols.map (w r))).sum := by
  simp only [List.map_cons,digits_cons,List.sum_map_add,List.sum_map_mul_left]

theorem digits_balance {A B : Type} (rows : List A) (cols : List B) (w : A → B → ℕ)
    (ys : List A) (hy : ys.Sublist rows)
    (h : ∀ c ∈ cols, (rows.map fun r => w r c).sum ≤ 8) :
    2*(ys.map fun r => digits (cols.map (w r))).sum =
        (rows.map fun r => digits (cols.map (w r))).sum ↔
      ∀ c ∈ cols, 2*(ys.map fun r => w r c).sum = (rows.map fun r => w r c).sum := by
  induction cols with
  | nil =>
    have ez (zs : List A) : (zs.map fun r => digits (([] : List B).map (w r))).sum = 0 := by
      induction zs with
      | nil => rfl
      | cons a zs ih => rw [List.map_cons,List.sum_cons,ih];rfl
    rw [ez ys,ez rows];simp
  | cons c cs ih =>
    obtain ⟨hc,ht⟩ := List.forall_mem_cons.mp h
    have le := (hy.map (fun r => w r c)).sum_le_sum (fun _ _ => Nat.zero_le _)
    rw [digits_split,digits_split,List.forall_mem_cons,← ih ht]
    omega

end Atlas.Discrepancy.BitModel
