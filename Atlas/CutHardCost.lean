import Atlas.CutHardGadget

/-! A uniform program in the typed binary model for the simple graph map.
Variable compression uses one bounded list pass per literal. Vertex labels
are generated with list ranks and affine operations. -/
namespace Atlas.Discrepancy.BitModel.Cut
variable {A B : Type} [Wire A] [Wire B]

theorem put {f : A → B} {g : A → List B} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => f x :: g x) :=
  (hf.thenDo (.prim .single)).listJoin hg

theorem names_cost : Fast names := by
  have h : Fast (fun x : Clause => x) := .prim .copy
  exact put h.out₁.out₁ (put h.out₂.out₁.out₁ (put h.out₂.out₂.out₁ (.fixed [])))

theorem occurrences_cost : Fast occurrences := by
  change Fast (fun x : Formula => x.flatMap names)
  simp only [List.flatMap_def]
  exact names_cost.mapList.thenDo (.prim .flatten)

theorem slot_cost : Fast (fun x : List ℕ × ℕ => slot x.1 x.2) := by
  have h : Fast (fun x : ℕ × ℕ => x) := .prim .copy
  have k : Fast (fun x : List ℕ × ℕ => x) := .prim .copy
  have hb : Fast (fun p : ℕ × ℕ => below p.1 p.2) :=
    (h.out₂.ltNat h.out₁).branchOn (.fixed 1) (.fixed 0)
  exact ((k.out₂.zipOut k.out₁).thenDo hb.each).sumOf

theorem posV_cost : Fast posV :=
  ((Fast.fixed 2).mul (.prim .copy)).add (.fixed 1)

theorem negV_cost : Fast negV :=
  ((Fast.fixed 2).mul (.prim .copy)).add (.fixed 2)

theorem opposite_cost : Fast (fun x : List ℕ × Literal => opposite x.1 x.2) := by
  have h : Fast (fun x : List ℕ × Literal => x) := .prim .copy
  have i := (h.out₁.zipOut h.out₂.out₁).thenDo slot_cost
  exact h.out₂.out₂.branchOn (i.thenDo negV_cost) (i.thenDo posV_cost)

theorem origin_cost : Fast (fun x : List ℕ × ℕ => origin x.1 x.2) := by
  have h : Fast (fun x : List ℕ × ℕ => x) := .prim .copy
  exact (((Fast.fixed 2).mul h.out₁.length).add (.fixed 1)).add
    ((Fast.fixed 5).mul h.out₂)

theorem triangles_cost {u v w r : A → ℕ} (hu : Fast u) (hv : Fast v)
    (hw : Fast w) (hr : Fast r) : Fast (fun x => triangles (u x) (v x) (w x) (r x)) := by
  have a := hr.add (.fixed 1)
  have b := hr.add (.fixed 2)
  have c := hr.add (.fixed 3)
  have d := hr.add (.fixed 4)
  have t : Fast (fun x => [(0,r x+2),(0,r x+4),(r x+2,r x+4)] : A → List EdgeCode) :=
    put ((Fast.fixed 0).zipOut b) (put ((Fast.fixed 0).zipOut d) (put (b.zipOut d) (.fixed [])))
  have s := put (hr.zipOut a) (put (hr.zipOut c) (put (a.zipOut c) t))
  exact put (hu.zipOut hr) (put (hv.zipOut a) (put (hw.zipOut b) (put (c.zipOut d) s)))

theorem block_cost : Fast (fun x : List ℕ × Clause × ℕ => block x.1 x.2) := by
  have h : Fast (fun x : List ℕ × Clause × ℕ => x) := .prim .copy
  exact triangles_cost
    ((h.out₁.zipOut h.out₂.out₁.out₁).thenDo opposite_cost)
    ((h.out₁.zipOut h.out₂.out₁.out₂.out₁).thenDo opposite_cost)
    ((h.out₁.zipOut h.out₂.out₁.out₂.out₂).thenDo opposite_cost)
    ((h.out₁.zipOut h.out₂.out₂).thenDo origin_cost)

theorem links_cost : Fast links :=
  (Fast.prim .ranks).thenDo (posV_cost.zipOut negV_cost).mapList

theorem cutEdges_cost : Fast cutEdges := by
  have hi : Fast indexed := (Fast.prim .copy).listZip (.prim .ranks)
  have h := ((occurrences_cost.zipOut hi).thenDo block_cost.each).thenDo (.prim .flatten)
  change Fast (fun f => links (occurrences f) ++ (indexed f).flatMap (block (occurrences f)))
  simp only [List.flatMap_def]
  exact (occurrences_cost.thenDo links_cost).listJoin h

theorem cutVertices_cost : Fast cutVertices := by
  have twice : Fast (fun _ : ℕ => [false,false]) := .fixed _
  have five : Fast (fun _ : Clause => [false,false,false,false,false]) := .fixed _
  change Fast (fun f => [false] ++ (occurrences f).flatMap (fun _ => [false,false]) ++
    f.flatMap (fun _ => [false,false,false,false,false]))
  simp only [List.flatMap_def]
  exact ((Fast.fixed [false]).listJoin
    ((occurrences_cost.thenDo twice.mapList).thenDo (.prim .flatten))).listJoin
      (five.mapList.thenDo (.prim .flatten))

theorem target_cost : Fast target :=
  occurrences_cost.length.add ((Fast.fixed 8).mul (.prim .len))

theorem build_cost : Fast build :=
  cutVertices_cost.zipOut (cutEdges_cost.zipOut (target_cost.zipOut (.fixed 0)))

theorem build_binary_bound :
    ∃ t p, Runs build t ∧ Poly p ∧ ∀ f, t f + width (build f) ≤ p (width f) :=
  build_cost.bit_bound

end Atlas.Discrepancy.BitModel.Cut
