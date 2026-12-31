import Atlas.SourceHardness

/-! Closed form construction sizes. The bounds on printed instances do
not depend on the magnitudes of variable identifiers. -/
namespace Atlas.Discrepancy.BitModel
namespace Cook

theorem blocks_length {A B : Type} (xs : List A) (f : A → List B) (n : ℕ)
    (h : ∀ a, (f a).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,add_comm]

variable {A : Type}
theorem local_count (E : Alphabet A) (M : Local A) (t i : ℕ) :
    (localRules E M t i).length = 6 * E.enum.length^3 := by
  have h (u : Bool) (l a : A) : (E.enum.flatMap (gate E M t i u l a)).length =
      E.enum.length * 3 := blocks_length _ _ _ (fun _ => rfl)
  unfold localRules
  rw [blocks_length _ _ _ (fun u => blocks_length _ _ _ (fun l =>
    blocks_length _ _ _ (h u l)))]
  change 2 * _ = _
  ring

def rejected (E : Alphabet A) (M : Local A) := E.enum.filter (fun a => !M.read a)
theorem finish_count (E : Alphabet A) (M : Local A) (T : ℕ) :
    (finishRules E M T).length = (rejected E M).length := by
  unfold finishRules rejected
  generalize E.enum = xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.filter_cons]
    cases M.read a <;> simp [requireBit,add_comm]

theorem tableau_count (E : Alphabet A) (M : Local A) (x : List Bool) (T : ℕ) :
    (tableau E M x T).length =
      T+1 + 6*E.enum.length^3*T*(T+1) + (rejected E M).length := by
  rw [tableau,List.length_append,List.length_append,finish_count,beginRules,
    blocks_length _ _ 1 (fun _ => rfl),stepRules,blocks_length _ _ _ (fun t =>
      blocks_length _ _ _ (local_count E M t)),List.length_range,List.length_range]
  ring

end Cook
namespace Pack

theorem column_count (f : Formula) : (columns f).length = 1 + 4*f.length := by
  rw [columns,List.length_cons,Cook.blocks_length _ _ 4 (fun _ => rfl)]
  omega

theorem item_bound (f : Formula) : (toWeights f).length ≤ 2 + 14*f.length := by
  have h : (columns f).flatten.length = 2 + 14*f.length := by
    induction f with
    | nil => rfl
    | cons c f ih =>
      simp only [columns,List.flatMap_cons,List.flatten_append,List.flatten_cons,List.flatten_nil,List.length_append,
        List.length_cons,opposite,rowCheck,List.length_nil] at *
      omega
  rw [toWeights,List.length_map,items,← h]
  exact List.Sublist.length_le (List.dedup_sublist _)

theorem radix_size (l : List ℕ) (h : ∀ d ∈ l, d ≤ 8) :
    digits l < 2^(4*l.length) := by
  induction l with
  | nil => decide
  | cons d ds ih =>
    obtain ⟨hd,hds⟩ := List.forall_mem_cons.mp h
    rw [digits_cons,List.length_cons,mul_add,pow_add]
    have := ih hds
    norm_num
    omega

theorem weight_size (f : Formula) (w : ℕ) (h : w ∈ toWeights f) :
    w.size ≤ 4 + 16*f.length := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
  have b := radix_size ((columns f).map (multiplicity r)) (by
    intro d hd
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    rw [occurs]
    exact List.count_le_length.trans (small_columns f c hc))
  rw [List.length_map,column_count] at b
  apply Nat.size_le.mpr
  convert b using 2
  ring

theorem printed_width (f : Formula) :
    width (toWeights f) ≤ (2+14*f.length) * (10+32*f.length) + 1 := by
  have h := width_bound (toWeights f) (9+32*f.length) (by
    intro w hw
    rw [width_num]
    have := weight_size f w hw
    omega)
  rw [show 9+32*f.length+1 = 10+32*f.length by omega] at h
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (item_bound f)) 1)

end Pack
end Atlas.Discrepancy.BitModel
