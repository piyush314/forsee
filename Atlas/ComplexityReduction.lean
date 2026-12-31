import Atlas.ComplexityMatrix

/-! Explicit dense output maps for Theorem 5.2. The first map prints the
integer signless matrix and the second prints the columns of the incidence
block. The numerical bounds apply to all entries and the threshold. -/
namespace Atlas.Discrepancy.BitModel
open Finset
variable {A B C D : Type} [Wire A] [Wire B] [Wire C] [Wire D]

def formGrid (f : A × B × C → D) (x : A × List B × List C) :=
  x.2.1.map (fun i => x.2.2.map (fun j => f (x.1,i,j)))

theorem Fast.fillRectangle {f : A × B × C → D} (hf : Fast f) : Fast (formGrid f) := by
  have h : Fast (fun x : (A × B) × C => x) := .prim .copy
  have hi : Fast (fun x : (A × B) × List C => x.2.map (fun j => f (x.1.1,x.1.2,j))) :=
    ((h.out₁.out₁.zipOut (h.out₁.out₂.zipOut h.out₂)).thenDo hf).each
  have h' : Fast (fun x : (A × List C) × B => x) := .prim .copy
  have h'' : Fast (fun x : A × List B × List C => x) := .prim .copy
  exact ((h''.out₁.zipOut h''.out₂.out₂).zipOut h''.out₂.out₁).thenDo
    (((h'.out₁.out₁.zipOut h'.out₂).zipOut h'.out₁.out₂).thenDo hi).each

theorem grid_lists {A B C D : Type} {m n : ℕ} (f : A × B × C → D)
    (a : A) (u : List B) (v : List C) (i : Fin m → B) (j : Fin n → C)
    (hi : List.ofFn i = u) (hj : List.ofFn j = v) :
    formGrid f (a,u,v) = List.ofFn (fun k => List.ofFn (fun l => f (a,i k,j l))) := by
  subst u v
  simp only [formGrid,List.map_ofFn,Function.comp_def]

theorem range_indexed (n : ℕ) : List.ofFn (fun i : Fin n => i.val) = List.range n := by
  apply List.ext_getElem <;> simp

def edgeBit (e : EdgeCode) (i : ℕ) :=
  (if decide (i = e.1) then 1 else 0 : ℕ) + (if decide (i = e.2) then 1 else 0)

def qCell (x : List EdgeCode × ℕ × ℕ) : ZPair :=
  ((x.1.map fun e => edgeBit e x.2.1 * edgeBit e x.2.2).sum,0)

def hCell (x : Bool × EdgeCode × ℕ) : ZPair := (edgeBit x.2.1 x.2.2,0)

theorem edgeBit_fast : Fast (fun p : EdgeCode × ℕ => edgeBit p.1 p.2) := by
  have h : Fast (fun x : EdgeCode × ℕ => x) := .prim .copy
  exact ((h.out₂.same h.out₁.out₁).branchOn (.fixed 1) (.fixed 0)).add
    ((h.out₂.same h.out₁.out₂).branchOn (.fixed 1) (.fixed 0))

theorem qCell_fast : Fast qCell := by
  have h : Fast (fun p : (ℕ × ℕ) × EdgeCode => p) := .prim .copy
  have hh : Fast (fun p : List EdgeCode × ℕ × ℕ => p) := .prim .copy
  have hm := (((h.out₂.zipOut h.out₁.out₁).thenDo edgeBit_fast).mul
    ((h.out₂.zipOut h.out₁.out₂).thenDo edgeBit_fast)).each
  exact ((hh.out₂.zipOut hh.out₁).thenDo hm).sumOf.zipOut (.fixed 0)

theorem hCell_fast : Fast hCell :=
  ((Fast.prim .snd).thenDo edgeBit_fast).zipOut (.fixed 0)

def denseSignless (g : GraphData) (i j : Fin (graphDim g)) :=
  qCell (edgesOf g,i.val,j.val)

def hTable (g : GraphData) (j : Fin (edgesOf g).length) (i : Fin (graphDim g)) :=
  hCell (true,(edgesOf g).get j,i.val)

def graphLevel (g : GraphData) := ((edgesOf g).length + (signedCut g).2,(signedCut g).1)

def printQ (g : GraphData) : MatrixData :=
  (g.1,formGrid qCell (edgesOf g,List.range (graphDim g),List.range (graphDim g)),graphLevel g)
def printH (g : GraphData) : MatrixData :=
  (g.1,formGrid hCell (true,edgesOf g,List.range (graphDim g)),graphLevel g)

theorem graphLevel_fast : Fast graphLevel := by
  have h : Fast (fun g : GraphData => g) := .prim .copy
  exact (h.out₂.out₁.length.add h.out₂.out₂.out₂).zipOut h.out₂.out₂.out₁

theorem printQ_fast : Fast printQ := by
  have h : Fast (fun g : GraphData => g) := .prim .copy
  have ix := h.out₁.thenDo (.prim .ranks)
  exact h.out₁.zipOut (((h.out₂.out₁.zipOut (ix.zipOut ix)).thenDo qCell_fast.fillRectangle).zipOut graphLevel_fast)

theorem printH_fast : Fast printH := by
  have h : Fast (fun g : GraphData => g) := .prim .copy
  have ix := h.out₁.thenDo (.prim .ranks)
  exact h.out₁.zipOut ((((Fast.fixed true).zipOut (h.out₂.out₁.zipOut ix)).thenDo hCell_fast.fillRectangle).zipOut
    graphLevel_fast)

theorem printedQ (g : GraphData) : matrixRows (printQ g) = packed (denseSignless g) :=
  grid_lists qCell _ _ _ _ _ (range_indexed (graphDim g)) (range_indexed (graphDim g))

theorem printedH (g : GraphData) : matrixRows (printH g) = packed (hTable g) :=
  grid_lists hCell _ _ _ _ _ (List.ofFn_get (edgesOf g)) (range_indexed (graphDim g))

theorem graphLevel_value (g : GraphData) : evalZ (graphLevel g) = graphTarget g := by
  simp [evalZ,graphLevel,graphTarget]
  ring

theorem edgeBit_value {g : GraphData} (h : SimpleCode g) (j : Fin (edgesOf g).length)
    (i : Fin (graphDim g)) :
    (edgeBit ((edgesOf g).get j) i.val : ℝ) = edgeRows (fromV h) (toV h) j i := by
  simp [edgeBit,edgeRows,Fin.ext_iff,fromV,toV]

theorem denseSignless_value {g : GraphData} (h : SimpleCode g) :
    readMatrix (denseSignless g) = signless (fromV h) (toV h) := by
  ext i k
  simp only [readMatrix,Matrix.of_apply,evalZ,denseSignless,qCell,Nat.cast_zero,sub_zero,
    sum_by_index,Nat.cast_sum,Nat.cast_mul,edgeBit_value h]
  rfl

theorem hTable_value {g : GraphData} (h : SimpleCode g) :
    (readMatrix (hTable g)).transpose = incidenceBlock (fromV h) (toV h) := by
  ext i j
  simp only [readMatrix,Matrix.transpose_apply,Matrix.of_apply,evalZ,hTable,hCell,
    Nat.cast_zero,sub_zero,edgeBit_value h]
  rfl

theorem static_decoded (a : MatrixData) (w : Fin (matrixDim a) → Fin (matrixDim a) → ZPair)
    (hw : matrixRows a = packed w) :
    StaticYes a ↔ ∃ b : Fin (matrixDim a) → Bool,
      quad (readMatrix w) (fun i => signError (b i)) ≤ evalZ (matrixLevel a) := by
  constructor
  · rintro ⟨v,hv,h⟩
    rw [packed_inj (hw.symm.trans hv)]
    exact h
  · exact fun h => ⟨w,hw,h⟩

theorem dynamic_decoded (a : MatrixData) {m : ℕ} (w : Fin m → Fin (matrixDim a) → ZPair)
    (hw : matrixRows a = packed w) :
    DynamicYes a ↔ ∃ b : Fin (matrixDim a) → Bool,
      loss (readMatrix w).transpose 0 (fun i => signError (b i)) ≤ evalZ (matrixLevel a) := by
  have hm : m = (matrixRows a).length := (rectangular_packed w).1.symm.trans
    (congrArg List.length hw.symm)
  subst m
  constructor
  · rintro ⟨v,hv,h⟩
    rw [packed_inj (hw.symm.trans hv)]
    exact h
  · exact fun h => ⟨w,hw,h⟩

theorem printQ_correct {g : GraphData} (h : SimpleCode g) :
    graphRounding true g ↔ StaticYes (printQ g) := by
  rw [static_decoded (printQ g) (denseSignless g) (printedQ g), denseSignless_value h]
  change graphRounding true g ↔ ∃ b : Fin (graphDim g) → Bool,
    quad (signless (fromV h) (toV h)) (fun i => signError (b i)) ≤ evalZ (graphLevel g)
  rw [graphLevel_value]
  exact ⟨fun ⟨_,hb⟩ => hb,fun hb => ⟨h,hb⟩⟩

theorem printH_correct {g : GraphData} (h : SimpleCode g) :
    graphRounding false g ↔ DynamicYes (printH g) := by
  rw [dynamic_decoded (printH g) (hTable g) (printedH g), hTable_value h]
  change graphRounding false g ↔ ∃ b : Fin (graphDim g) → Bool,
    loss (incidenceBlock (fromV h) (toV h)) 0 (fun i => signError (b i)) ≤ evalZ (graphLevel g)
  rw [graphLevel_value]
  exact ⟨fun ⟨_,hb⟩ => hb,fun hb => ⟨h,hb⟩⟩

def boundedLevel (a : MatrixData) (k : ℕ) :=
  (matrixLevel a).1 ≤ k ∧ (matrixLevel a).2 ≤ k

def boundedPSD (a : MatrixData) (k : ℕ) :=
  boundedLevel a k ∧
    ∃ w : Fin (matrixDim a) → Fin (matrixDim a) → ZPair, matrixRows a = packed w ∧
      (readMatrix w).PosSemidef ∧ (∀ i j, (w i j).1 ≤ k ∧ (w i j).2 = 0)

def boundedBinary (a : MatrixData) (k : ℕ) :=
  boundedLevel a k ∧
    ∃ (m : ℕ) (w : Fin m → Fin (matrixDim a) → ZPair), m ≤ k ∧ matrixRows a = packed w ∧
      (∀ i j, (w i j).1 ≤ 1 ∧ (w i j).2 = 0)

theorem graphLevel_bound (g : GraphData) :
    (graphLevel (graphMap g)).1 ≤ graphPoly (graphDim (graphMap g)) ∧
    (graphLevel (graphMap g)).2 ≤ graphPoly (graphDim (graphMap g)) := by
  obtain ⟨h,hz,hc⟩ := graphMap_valid g
  have hm := edge_limit h
  simp only [graphLevel,graphPoly,hz]
  omega

theorem denseSignless_bound {g : GraphData} (h : SimpleCode g) (i j : Fin (graphDim g)) :
    (denseSignless g i j).1 ≤ (edgesOf g).length := by
  obtain ⟨n,hn,he⟩ := signless_entry _ _ (separate_ends h) i j
  rw [Fintype.card_fin] at hn
  have ht : ((denseSignless g i j).1 : ℝ) = (n : ℝ) := by
    rw [← he,← denseSignless_value h]
    change _ = _ - ((0:ℕ) : ℝ)
    simp
  exact (show (denseSignless g i j).1 = n by exact_mod_cast ht).trans_le hn

theorem hTable_bound {g : GraphData} (h : SimpleCode g) (j : Fin (edgesOf g).length)
    (i : Fin (graphDim g)) : (hTable g j i).1 ≤ 1 := by
  have he := incidence_binary _ _ (separate_ends h) i j
  rw [← hTable_value h] at he
  have ht : ((hTable g j i).1 : ℝ) ≤ 1 := by
    have hv : ((hTable g j i).1 : ℝ) = (readMatrix (hTable g)).transpose i j := by
      change _ = _ - ((0:ℕ) : ℝ)
      simp
    rw [hv]
    rcases he with he|he
    · rw [he];norm_num
    · exact he.le
  exact_mod_cast ht

theorem printQ_bound (g : GraphData) :
    boundedPSD (printQ (graphMap g)) (graphPoly (matrixDim (printQ (graphMap g)))) := by
  have hv := (graphMap_valid g).1
  refine ⟨graphLevel_bound g,denseSignless (graphMap g),printedQ _,?_,fun i j => ⟨?_,rfl⟩⟩
  · rw [denseSignless_value hv]
    exact signless_psd _ _
  · exact (denseSignless_bound hv i j).trans ((edge_limit hv).trans (Nat.le_add_right _ 1))

theorem printH_bound (g : GraphData) :
    boundedBinary (printH (graphMap g)) (graphPoly (matrixDim (printH (graphMap g)))) := by
  have hv := (graphMap_valid g).1
  exact ⟨graphLevel_bound g,_,hTable (graphMap g),(edge_limit hv).trans (Nat.le_add_right _ 1),
    printedH _,fun i j => ⟨hTable_bound hv i j,rfl⟩⟩

theorem static_reduction_bits (g : GraphData) :
    cutLang g ↔ StaticYes (printQ (graphMap g)) :=
  (graphMap_spec g).trans ((graph_equivalence true _).trans (printQ_correct (graphMap_valid g).1))

theorem dynamic_reduction_bits (g : GraphData) :
    cutLang g ↔ DynamicYes (printH (graphMap g)) :=
  (graphMap_spec g).trans ((graph_equivalence false _).trans (printH_correct (graphMap_valid g).1))

/-- The verifier works on arbitrary signed matrices. Hardness holds even
when all reduction outputs are positive semidefinite with nonnegative
entries and all magnitudes at most n² + 1. -/
theorem static_strong_complete (src : Complete cutLang) :
    InNP StaticYes ∧ StrongHard StaticYes matrixDim boundedPSD :=
  ⟨static_membership,strong_from src.2 graphPoly_poly (graphMap_fast.thenDo printQ_fast)
    static_reduction_bits printQ_bound⟩

/-- For unrestricted dynamic rank the verifier works on arbitrary signed
blocks and the reduction needs only binary blocks. -/
theorem dynamic_strong_complete (src : Complete cutLang) :
    InNP DynamicYes ∧ StrongHard DynamicYes matrixDim boundedBinary :=
  ⟨dynamic_membership,strong_from src.2 graphPoly_poly (graphMap_fast.thenDo printH_fast)
    dynamic_reduction_bits printH_bound⟩

end Atlas.Discrepancy.BitModel
