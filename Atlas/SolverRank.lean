import Atlas.SolverSearch

/-! Executable rank by pivoting the rows, with a row-space proof over ℝ.
The same elimination kernel supplies null directions during rounding. -/
namespace Atlas.Discrepancy.Ellipsoid
open Finset Matrix Submodule Module
variable {I P : Type*} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]

def eliminateQ (D : Data I P) (i : I) (j : P) : Data I P :=
  let entries := table (fun k => (table (fun p => D.rows k p - D.rows k j / D.rows i j * D.rows i p), (0:ℕ)))
  ⟨fun k => (entries k).1, D.bias⟩

theorem lift_eliminate (D : Data I P) (i : I) (j : P) :
    (rowsR (eliminateQ D i j) : I → P → ℝ) = eliminate (rowsR D) i j := by
  funext k p
  simp [rowsR,eliminateQ,table_eq,eliminate]

def pivotsQ (D : Data I P) (i : I) := univ.filter (fun j => D.rows i j ≠ 0)

def rankLoop : List I → Data I P → ℕ
  | [], _ => 0
  | i::s, D =>
    if h : (pivotsQ D i).Nonempty then rankLoop s (eliminateQ D i ((pivotsQ D i).min' h)) + 1
    else rankLoop s D

def rankQ (D : Data I P) : ℕ := rankLoop (univ.sort (· ≤ ·)) D

noncomputable section
def rowSpan (V : I → P → ℝ) (s : List I) := span ℝ (V '' {i | i ∈ s})

omit [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P] in
theorem rowSpan_cons (V : I → P → ℝ) (s : List I) (i : I) :
    rowSpan V (i::s) = span ℝ {V i} ⊔ rowSpan V s := by
  have h : {k | k ∈ i::s} = Insert.insert i {k | k ∈ s} := by ext; simp
  rw [rowSpan,h,Set.image_insert_eq,span_insert]
  rfl

omit [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P] in
theorem pivot_span (V : I → P → ℝ) (s : List I) (i : I) (j : P) :
    rowSpan V (i::s) = span ℝ {V i} ⊔ rowSpan (eliminate V i j) s := by
  let A := span ℝ {V i}
  let B := rowSpan V s
  let C := rowSpan (eliminate V i j) s
  have hi : V i ∈ A := subset_span (Set.mem_singleton _)
  have e (k : I) : eliminate V i j k = V k - (V k j / V i j) • V i := rfl
  rw [rowSpan_cons]
  apply le_antisymm
  · refine sup_le le_sup_left (span_le.mpr ?_)
    rintro _ ⟨k,hk,rfl⟩
    have h : eliminate V i j k ∈ C := subset_span ⟨k,hk,rfl⟩
    have ha : (V k j / V i j) • V i ∈ A ⊔ C := (show A ≤ A ⊔ C from le_sup_left) (A.smul_mem _ hi)
    have hc : eliminate V i j k ∈ A ⊔ C := (show C ≤ A ⊔ C from le_sup_right) h
    rw [e] at hc
    exact sub_add_cancel (V k) ((V k j / V i j) • V i) ▸ (A ⊔ C).add_mem hc ha
  · refine sup_le le_sup_left (span_le.mpr ?_)
    rintro _ ⟨k,hk,rfl⟩
    have h : V k ∈ B := subset_span ⟨k,hk,rfl⟩
    rw [e]
    exact (A ⊔ B).sub_mem ((show B ≤ A ⊔ B from le_sup_right) h) ((show A ≤ A ⊔ B from le_sup_left) (A.smul_mem _ hi))

omit [Fintype I] [LinearOrder I] [LinearOrder P] in
theorem pivot_rank (V : I → P → ℝ) (s : List I) (i : I) (j : P) (h : V i j ≠ 0) :
    finrank ℝ (rowSpan V (i::s)) = finrank ℝ (rowSpan (eliminate V i j) s) + 1 := by
  let A := span ℝ {V i}
  let B := rowSpan (eliminate V i j) s
  have hz (x : P → ℝ) (hx : x ∈ B) : x j = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k,_,rfl⟩ := hx
      simp [eliminate,h]
    | zero => rfl
    | add _ _ _ _ a b => simp [a,b]
    | smul _ _ _ a => simp [a]
  have hj : Disjoint B A := disjoint_span_singleton.mpr fun hm => (h (hz _ hm)).elim
  have hv : V i ≠ 0 := fun hv => h (congrFun hv j)
  have hf := finrank_sup_add_finrank_inf_eq B A
  rw [hj.eq_bot,finrank_bot,Nat.add_zero,show finrank ℝ A = 1 from finrank_span_singleton hv] at hf
  rw [pivot_span V s i j,sup_comm]
  exact hf

theorem rankLoop_spec (s : List I) (D : Data I P) :
    rankLoop s D = finrank ℝ (rowSpan (rowsR D) s) := by
  induction s generalizing D with
  | nil =>
    rw [rowSpan,show {i : I | i ∈ ([] : List I)} = ∅ by ext; simp]
    rw [Set.image_empty,span_empty,finrank_bot,rankLoop]
  | cons i s ih =>
    rw [rankLoop]
    split
    · next h =>
      let j := (pivotsQ D i).min' h
      have hj : rowsR D i j ≠ 0 := by
        simpa [rowsR] using (mem_filter.mp ((pivotsQ D i).min'_mem h)).2
      rw [ih,lift_eliminate,pivot_rank _ s i j hj]
    · next h =>
      have hz : rowsR D i = 0 := by
        funext j
        have he : D.rows i j = 0 := by
          apply Classical.byContradiction
          intro hn
          exact h ⟨j,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
        simp [rowsR,he]
      rw [ih,rowSpan_cons,hz,span_singleton_eq_bot.mpr rfl,bot_sup_eq]

theorem rankQ_spec (D : Data I P) : rankQ D = (rowsR D).rank := by
  rw [rankQ,rankLoop_spec,Matrix.rank_eq_finrank_span_row,rowSpan]
  rw [show {i : I | i ∈ (univ.sort (· ≤ ·))} = Set.univ by ext; simp,Set.image_univ]
  rfl

end
end Atlas.Discrepancy.Ellipsoid
