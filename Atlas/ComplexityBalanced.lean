import Atlas.ComplexityPartition

/-! A bit-program proof of the reduction in Proposition D.1. Inputs are
lists of positive binary weights. Invalid lists are rejected. -/
namespace Atlas.Preconditioning
open Atlas.Discrepancy.BitModel

def sliceScore (xs ys : List ℕ) := 2 * (ys.sum^2 + (xs.sum-ys.sum)^2)

def balancedThreshold (xs : List ℕ) :=
  validItems xs = true ∧ ∃ ys : List ℕ, ys.Sublist xs ∧ 2*ys.length = xs.length ∧
    sliceScore xs ys ≤ xs.sum^2

theorem balanced_language (xs : List ℕ) : splitYes true xs ↔ balancedThreshold xs := by
  simp only [splitYes,balancedThreshold,acceptPair,if_true,Bool.and_eq_true,
    decide_eq_true_eq,sliceScore]
  refine and_congr_right fun _ => exists_congr fun ys => and_congr_right fun hy =>
    and_congr_right fun _ => ?_
  exact (integer_threshold _ _ (hy.sum_le_sum fun _ _ => Nat.zero_le _)).symm

def augmented (xs : List ℕ) := xs.map (fun n => n+1)
def dummies (xs : List ℕ) := xs.map (fun _ => 1 : ℕ → ℕ)
def paddedList (xs : List ℕ) := augmented xs ++ dummies xs

def paddedCode (xs : List ℕ) := if validItems xs then paddedList xs else []

theorem paddedCode_fast : Fast paddedCode := by
  have a : Fast augmented := ((Fast.prim .copy).add (.fixed 1)).mapList
  have d : Fast dummies := (Fast.fixed 1).mapList
  exact validItems_fast.branchOn (a.listJoin d) (.fixed [])

theorem padded_dimensions (xs : List ℕ) :
    (paddedList xs).length = 2*xs.length ∧ (paddedList xs).sum = xs.sum + 2*xs.length := by
  constructor
  · simp [paddedList,augmented,dummies,two_mul]
  · simp only [paddedList,List.sum_append,augmented,dummies]
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons];omega

theorem padded_positive (xs : List ℕ) (h : validItems xs = true) :
    validItems (paddedList xs) = true := by
  apply (validItems_iff _).mpr
  refine ⟨?_,?_⟩
  · rw [← List.length_pos_iff,(padded_dimensions xs).1]
    exact Nat.mul_pos (by decide) (List.length_pos_iff.mpr ((validItems_iff xs).mp h).1)
  · simp [paddedList,augmented,dummies]
    rintro n (⟨a,_,rfl⟩|⟨_,rfl⟩) <;> omega

theorem padded_bits (xs : List ℕ) : width (paddedCode xs) ≤ 6*width xs+1 := by
  unfold paddedCode
  split
  · unfold paddedList
    have e := width_append (augmented xs) (dummies xs)
    suffices width (augmented xs) + width (dummies xs) ≤ 6*width xs+2 by omega
    clear * - xs
    unfold augmented dummies
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have h := size_add x 1
      rw [Nat.size_one] at h
      simp only [List.map_cons,width_cons,width_num,Nat.size_one]
      omega
  · rw [width_nil];omega

theorem augmented_subseq (xs : List ℕ) (a : List Bool) :
    (subseq (augmented xs) a).length = (subseq xs a).length ∧
    (subseq (augmented xs) a).sum = (subseq xs a).sum + (subseq xs a).length := by
  induction xs generalizing a with
  | nil => simp [augmented,subseq]
  | cons x xs ih =>
    cases a with
    | nil => simp [subseq]
    | cons b a =>
      have h := ih a
      change (subseq ((x+1)::augmented xs) (b::a)).length = _ ∧
        (subseq ((x+1)::augmented xs) (b::a)).sum = _
      cases b <;> simp only [subseq_cons,if_true,Bool.false_eq_true,if_false,
        List.length_cons,List.sum_cons] <;> omega

theorem dummy_subseq (xs : List ℕ) (a : List Bool) :
    (subseq (dummies xs) a).sum = (subseq (dummies xs) a).length := by
  induction xs generalizing a with
  | nil => simp [dummies,subseq]
  | cons x xs ih =>
    cases a with
    | nil => simp [subseq]
    | cons b a =>
      change (subseq (1::dummies xs) (b::a)).sum = (subseq (1::dummies xs) (b::a)).length
      cases b <;> simp [subseq_cons,ih,Nat.add_comm]

theorem padded_selection (xs : List ℕ) (a b : List Bool) (ha : a.length = xs.length) :
    let ys := subseq (paddedList xs) (a++b)
    ys.sum = ys.length + (subseq xs a).sum := by
  dsimp only [paddedList]
  rw [subseq_append _ _ _ _ (by simp [augmented,ha]), List.sum_append, List.length_append,
    (augmented_subseq xs a).1,(augmented_subseq xs a).2,dummy_subseq]
  omega

theorem complementary_mask (xs : List ℕ) (a : List Bool) (ha : a.length = xs.length) :
    (subseq xs a).length + (subseq (dummies xs) (a.map Bool.not)).length = xs.length := by
  induction xs generalizing a with
  | nil => simp [dummies,subseq]
  | cons x xs ih =>
    cases a with
    | nil => simp at ha
    | cons b a =>
      have h := ih a (by simpa using ha)
      change (subseq (x::xs) (b::a)).length +
        (subseq (1::dummies xs) ((b::a).map Bool.not)).length = _
      cases b <;> simp [subseq_cons] <;> omega

/-- Both directions use a concrete ordered list. The reverse direction
does not presume that a balanced witness chose one item from each pair. -/
theorem padding_correct (xs : List ℕ) : partitionLang xs ↔ balancedThreshold (paddedCode xs) := by
  rw [← balanced_language]
  by_cases h : validItems xs = true
  · rw [paddedCode,if_pos h]
    simp only [partitionLang,splitYes,h,padded_positive xs h,true_and,acceptPair,
      Bool.false_eq_true,if_false,if_true,Bool.and_eq_true,decide_eq_true_eq,
      (padded_dimensions xs).1,(padded_dimensions xs).2]
    constructor
    · rintro ⟨ys,hy,eq⟩
      obtain ⟨a,ha,rfl⟩ := sublist_mask hy
      let b := a.map Bool.not
      have len : (subseq (paddedList xs) (a++b)).length = xs.length := by
        unfold paddedList
        rw [subseq_append _ _ _ _ (by simp [augmented,ha]),List.length_append,
          (augmented_subseq xs a).1]
        exact complementary_mask xs a ha
      have wt := padded_selection xs a b ha
      dsimp only at wt
      exact ⟨_,subseq_sublist _ (a++b),by omega,by omega⟩
    · rintro ⟨ys,hy,he,hw⟩
      obtain ⟨b,hb,rfl⟩ := sublist_mask hy
      have hb' : b.length = 2*xs.length := hb.trans (padded_dimensions xs).1
      have e := padded_selection xs (b.take xs.length) (b.drop xs.length)
        (by simp [List.length_take,min_eq_left (show xs.length ≤ b.length by omega)])
      simp only [List.take_append_drop] at e
      exact ⟨_,subseq_sublist _ (b.take xs.length),by omega⟩
  · rw [paddedCode,if_neg h]
    simp [partitionLang,splitYes,h,show validItems [] = false by rfl]

theorem balanced_reduction_bits : Reduces partitionLang balancedThreshold :=
  ⟨paddedCode,paddedCode_fast,padding_correct⟩

theorem balanced_in_np : InNP balancedThreshold :=
  (split_membership true).sameLanguage balanced_language

theorem balanced_pseudo : Pseudo balancedThreshold := by
  obtain ⟨v,h,e⟩ := split_pseudo true
  exact ⟨v,h,fun xs => (e xs).trans (balanced_language _)⟩

/-- D.1 relative to the standard completeness of binary PARTITION. -/
theorem balanced_weak_complete (src : Complete partitionLang) :
    WeakComplete balancedThreshold :=
  ⟨src.via balanced_reduction_bits balanced_in_np, balanced_pseudo⟩

/-- An exact score optimizer on nonempty, even-length positive inputs
would solve every NP language by one polynomial reduction. The optimizer
returns twice the optimum to avoid fractions. -/
theorem exact_slice_hard (src : Complete partitionLang) (opt : List ℕ → ℕ)
    (hop : ∀ xs, validItems xs = true → 2 ∣ xs.length →
      IsLeast {v | ∃ ys : List ℕ, ys.Sublist xs ∧ 2*ys.length = xs.length ∧ sliceScore xs ys = v}
        (opt xs)) :
    Hard (fun xs => validItems xs = true ∧ opt xs ≤ xs.sum^2) := by
  refine Hard.via src.2 ⟨paddedCode,paddedCode_fast,fun xs => ?_⟩
  rw [padding_correct]
  by_cases h : validItems xs = true
  · rw [paddedCode,if_pos h]
    obtain ⟨⟨ys,hy,hc,he⟩,lo⟩ := hop (paddedList xs) (padded_positive xs h)
      (by rw [(padded_dimensions xs).1];exact dvd_mul_right _ _)
    constructor
    · rintro ⟨v,z,hz,e,ht⟩
      exact ⟨v,(lo ⟨z,hz,e,rfl⟩).trans ht⟩
    · rintro ⟨v,t⟩
      exact ⟨v,ys,hy,hc,he.trans_le t⟩
  · rw [paddedCode,if_neg h]
    simp [balancedThreshold,show validItems [] = false by rfl]
end Atlas.Preconditioning
