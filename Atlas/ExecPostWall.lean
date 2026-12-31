import Atlas.ExecPostDot

/-! Realize the minimum wall distance by a scan of the nonzero support.
Every wall evaluation branches on the sign and pays only for the branch
taken. The two vector scans for orientation and step length are separate. -/
namespace Atlas.Discrepancy.Execution.Post
open Ellipsoid BitCost Finset
variable {I : Type*} [Fintype I] [LinearOrder I]
variable {a b w : ℕ}

def liveTests (h : I → ℚ) := (enumeration I).map fun i => Op.same (h i) 0

def orientRun (h : I → ℚ) : (I → ℚ) × List Op :=
  let test := liveTests h
  if hn : (liveQ h).Nonempty then
    let i := (liveQ h).min' hn
    let read := [Op.less 0 (h i)]
    if 0 < h i then (h,test ++ read)
    else (-h,test ++ read ++ (enumeration I).map fun j => Op.negate (h j))
  else (h,test)

theorem orient_spec (h : I → ℚ) : (orientRun h).1 = orientQ h ∧
    (orientRun h).2.length ≤ 2*Fintype.card I + 1 := by
  simp only [orientRun,orientQ]
  split_ifs <;> simp only [liveTests,List.length_append,List.length_map,List.length_cons,
    List.length_nil,enum_length] <;> constructor <;> first | trivial | omega

theorem live_legal {h : I → ℚ} (hh : ∀ i, sized b (h i)) (hw : b ≤ w) :
    Within w (liveTests h) := by
  intro o ho
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ho
  exact ⟨fits_of (hh j) hw,fits_zero _⟩

theorem orient_legal {h : I → ℚ} (hh : ∀ i, sized b (h i)) (hw : b ≤ w) :
    Within w (orientRun h).2 := by
  have t (i : I) : Within w [.less 0 (h i)] := by
    simp only [within_cons,within_nil,and_true,legal]
    exact ⟨fits_zero _,fits_of (hh i) hw⟩
  have neg : Within w ((enumeration I).map fun j => Op.negate (h j)) := by
    intro o ho
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ho
    exact fits_of (hh j) hw
  have q := live_legal hh hw
  simp only [orientRun]
  split_ifs
  · exact q.append (t _)
  · exact (q.append (t _)).append neg
  · exact q

def wallRun (x h : ℚ) : ℚ × List Op :=
  if 0 < h then ((1-x)/h,[.less 0 h,.minus 1 x,.quot (1-x) h])
  else (x/(-h),[.less 0 h,.negate h,.quot x (-h)])

theorem wall_spec (x h : ℚ) :
    (wallRun x h).1 = wallQ x h ∧ (wallRun x h).2.length = 3 := by
  unfold wallRun wallQ
  split <;> exact ⟨rfl,rfl⟩

theorem wall_legal {x h : ℚ} (hx : sized a x) (hh : sized b h) (hw : a+1+b ≤ w) :
    sized (a+1+b) (wallRun x h).1 ∧ Within w (wallRun x h).2 := by
  have fx := fits_of hx (show a ≤ w by omega)
  have fh := fits_of hh (show b ≤ w by omega)
  unfold wallRun
  split <;> simp only [within_cons,within_nil,legal,and_true]
  · have hs := size_sub size_one hx
    exact ⟨sized_mono (by omega) (size_div hs hh),⟨fits_zero _,fh⟩,⟨fits_one _,fx⟩,
      fits_of hs (by omega),fh⟩
  · have hn := size_neg hh
    exact ⟨sized_mono (by omega) (size_div hx hn),⟨fits_zero _,fh⟩,fh,fx,fits_of hn (by omega)⟩

def wallFold (x h : I → ℚ) : List I → ℚ → ℚ × List Op
  | [],t => (t,[])
  | i::s,t =>
    let z := wallRun (x i) (h i)
    let r := wallFold x h s (min t z.1)
    (r.1,z.2 ++ [.minimum t z.1] ++ r.2)

omit [Fintype I] [LinearOrder I] in
theorem wall_fold_le (x h : I → ℚ) (s : List I) (t v : ℚ) :
    v ≤ (wallFold x h s t).1 ↔ v ≤ t ∧ ∀ i ∈ s, v ≤ wallQ (x i) (h i) := by
  induction s generalizing t with
  | nil => simp [wallFold]
  | cons i s ih => simp only [wallFold,ih,(wall_spec _ _).1,le_min_iff,List.forall_mem_cons,and_assoc]

omit [Fintype I] [LinearOrder I] in
theorem wall_fold_len (x h : I → ℚ) (s : List I) (t : ℚ) :
    (wallFold x h s t).2.length = 4*s.length := by
  induction s generalizing t with
  | nil => simp [wallFold]
  | cons i s ih =>
    simp only [wallFold,ih,(wall_spec _ _).2,List.length_append,List.length_cons,List.length_nil]
    omega

omit [Fintype I] [LinearOrder I] in
theorem wall_fold_legal {x h : I → ℚ} (hx : ∀ i, sized a (x i)) (hh : ∀ i, sized b (h i))
    (hw : a+1+b ≤ w) (s : List I) {t : ℚ} (ht : sized (a+1+b) t) :
    Within w (wallFold x h s t).2 := by
  induction s generalizing t with
  | nil => exact within_nil
  | cons i s ih =>
    have hz := wall_legal (hx i) (hh i) hw
    have hm : sized (a+1+b) (min t (wallRun (x i) (h i)).1) := by
      rw [min_def]; split <;> first | exact ht | exact hz.1
    refine (hz.2.append ?_).append (ih hm)
    simp only [within_cons,within_nil,legal,and_true]
    exact ⟨fits_of ht hw,fits_of hz.1 hw⟩

def stepRun (x h : I → ℚ) : ℚ × List Op :=
  let test := liveTests h
  if hn : (liveQ h).Nonempty then
    let i := (liveQ h).min' hn
    let z := wallRun (x i) (h i)
    let r := wallFold x h (((liveQ h).erase i).sort (· ≤ ·)) z.1
    (r.1,test ++ z.2 ++ r.2)
  else (0,test)

theorem step_spec (x h : I → ℚ) :
    (stepRun x h).1 = stepQ x h ∧ (stepRun x h).2.length ≤ 5*Fintype.card I := by
  simp only [stepRun,stepQ]
  split
  · next hn =>
    let i := (liveQ h).min' hn
    have hi : i ∈ liveQ h := min'_mem _ hn
    constructor
    · apply eq_of_forall_le_iff
      intro v
      simp only [wall_fold_le,(wall_spec _ _).1,le_inf'_iff,mem_sort,mem_erase]
      constructor
      · rintro ⟨hv,ha⟩ j hj
        by_cases e : j = i
        · subst j;exact hv
        exact ha j ⟨e,hj⟩
      · exact fun hv => ⟨hv _ hi,fun j hj => hv j hj.2⟩
    · simp only [liveTests,List.length_append,List.length_map,enum_length,(wall_spec _ _).2,
        wall_fold_len,length_sort]
      have a := card_erase_add_one hi
      have b := card_le_univ (liveQ h)
      change Fintype.card I + 3 + 4*((liveQ h).erase i).card ≤ _
      omega
  · simp only [liveTests,List.length_map,enum_length]
    exact ⟨trivial,by omega⟩

theorem step_legal {x h : I → ℚ} (hx : ∀ i, sized a (x i)) (hh : ∀ i, sized b (h i))
    (hw : a+1+b ≤ w) : Within w (stepRun x h).2 := by
  have ht := live_legal hh (show b ≤ w by omega)
  simp only [stepRun]
  split
  · next hn =>
    let i := (liveQ h).min' hn
    have hz := wall_legal (hx i) (hh i) hw
    exact (ht.append hz.2).append (wall_fold_legal hx hh hw _ hz.1)
  · exact ht

end Atlas.Discrepancy.Execution.Post
