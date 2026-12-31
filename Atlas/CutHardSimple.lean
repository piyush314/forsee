import Atlas.CutHardGadget

/-! The printed graph is simple for every formula, independent of satisfiability. -/
namespace Atlas.Discrepancy.BitModel.Cut

theorem opposite_range {xs : List ℕ} {l : Literal} (h : l.1 ∈ xs) (i : ℕ) :
    0 < opposite xs l ∧ opposite xs l < origin xs i := by
  have hq := slot_lt h
  unfold opposite origin posV negV
  split <;> omega

theorem triangles_nodup {u v w r : ℕ}
    (hv : 0 < v ∧ v < r) (hw : 0 < w ∧ w < r) :
    (triangles u v w r).Nodup := by
  simp [triangles]
  omega

theorem triangles_fit {u v w r : ℕ}
    (hu : 0 < u ∧ u < r) (hv : 0 < v ∧ v < r) (hw : 0 < w ∧ w < r)
    {e : EdgeCode} (he : e ∈ triangles u v w r) :
    e.1 < e.2 ∧ r ≤ e.2 ∧ e.2 < r+5 := by
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega

theorem block_valid {f : Formula} {z : Clause × ℕ} (hz : z ∈ indexed f) :
    (block (occurrences f) z).Nodup ∧ ∀ e ∈ block (occurrences f) z,
      e.1 < e.2 ∧ origin (occurrences f) z.2 ≤ e.2 ∧ e.2 < origin (occurrences f) z.2 + 5 := by
  obtain ⟨ha,hb,hc⟩ := occurs (indexed_mem hz).1
  have ha' := opposite_range (l := z.1.1) ha z.2
  have hb' := opposite_range (l := z.1.2.1) hb z.2
  have hc' := opposite_range (l := z.1.2.2) hc z.2
  exact ⟨triangles_nodup hb' hc',fun _ h => triangles_fit ha' hb' hc' h⟩

theorem block_disjoint (f : Formula) :
    ((indexed f).flatMap (block (occurrences f))).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun z hz => (block_valid hz).1,
    List.pairwise_iff_getElem.mpr ?_⟩
  intro i j hi hj hij
  change ((block (occurrences f) (indexed f)[i])).Disjoint (block (occurrences f) (indexed f)[j])
  intro e he hf
  have a := ((block_valid (List.getElem_mem hi)).2 e he).2.2
  have b := ((block_valid (List.getElem_mem hj)).2 e hf).2.1
  simp only [origin,indexed,List.getElem_zip,List.getElem_range] at a b
  omega

theorem links_valid {xs : List ℕ} {e : EdgeCode} (he : e ∈ links xs) :
    e.1 < e.2 ∧ e.2 < 2*xs.length+1 := by
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp he
  have hi := List.mem_range.mp h
  simp only [mates,posV,negV]
  omega

theorem edges_unique (f : Formula) : (cutEdges f).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_range.map ?_,block_disjoint _,?_⟩
  · intro i j h
    simp [mates,posV] at h
    omega
  intro e he h
  obtain ⟨z,hz,hb⟩ := List.mem_flatMap.mp h
  have a := (links_valid he).2
  have b := ((block_valid hz).2 e hb).2.1
  unfold origin at b
  omega

theorem simple_build (f : Formula) : SimpleCode (build f) := by
  refine ⟨edges_unique f,?_⟩
  intro e he
  rw [dim_build]
  rcases List.mem_append.mp he with h|h
  · obtain ⟨a,b⟩ := links_valid (xs := occurrences f) h
    exact ⟨a,by omega⟩
  obtain ⟨z,hz,hb⟩ := List.mem_flatMap.mp h
  obtain ⟨a,_,b⟩ := (block_valid (f := f) hz).2 e hb
  have i := (indexed_mem hz).2
  unfold origin at b
  exact ⟨a,by omega⟩

theorem small_build (f : Formula) : smallGraph (build f) = true := by
  obtain ⟨_,h,t⟩ := printed_sizes f
  rw [smallGraph,t,h,(graphCheck_iff _).mpr (simple_build _)]
  simp
  omega

end Atlas.Discrepancy.BitModel.Cut
