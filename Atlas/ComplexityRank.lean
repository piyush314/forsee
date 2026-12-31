import Atlas.ComplexityPartition

/-! Theorem 5.1. The input is the binary column v, also the factor of the
static metric. The verifier uses integer arithmetic throughout. -/
namespace Atlas.Discrepancy.BitModel
open Finset

theorem mask_weight {n : ℕ} (v : Fin n → ℕ) (b : Fin n → Bool) :
    (subseq (List.ofFn v) (List.ofFn b)).sum = ∑ i, if b i then v i else 0 := by
  induction n with
  | zero => simp [subseq]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,subseq_cons,Fin.sum_univ_succ]
    cases b 0 <;> simp [ih]

theorem list_weight (xs : List ℕ) (b : Fin xs.length → Bool) :
    (subseq xs (List.ofFn b)).sum = ∑ i, if b i then xs.get i else 0 := by
  simpa only [List.ofFn_get] using mask_weight xs.get b

theorem vector_mask (n : ℕ) (bs : List Bool) (h : bs.length = n) :
    ∃ b : Fin n → Bool, List.ofFn b = bs := by
  subst n
  exact ⟨bs.get,List.ofFn_get _⟩

def binaryColumn (xs : List ℕ) := columnBlock (fun i => (xs.get i : ℝ))

theorem binaryColumn_rank (xs : List ℕ) (h : validItems xs = true) :
    (binaryColumn xs).rank = 1 ∧
    (binaryColumn xs * (binaryColumn xs).transpose).rank = 1 := by
  obtain ⟨hne,hpos⟩ := (validItems_iff xs).mp h
  apply column_rank
  intro he
  let i : Fin xs.length := ⟨0,List.length_pos_iff.mpr hne⟩
  have hh : (xs.get i : ℝ) = 0 := congrFun he i
  exact (hpos _ (List.get_mem xs i)).ne' (by exact_mod_cast hh)

noncomputable def rankTest (static : Bool) (xs : List ℕ) (b : Fin xs.length → Bool) :=
  let e := fun i => (if b i then (1:ℝ) else 0) - 1/2
  if static then quad (binaryColumn xs * (binaryColumn xs).transpose) e
    else loss (binaryColumn xs) 0 e

def rankYes (static : Bool) (xs : List ℕ) :=
  validItems xs = true ∧ ∃ b, rankTest static xs b = 0

theorem rankTest_iff (static : Bool) (xs : List ℕ) (b : Fin xs.length → Bool) :
    rankTest static xs b = 0 ↔ 2*(subseq xs (List.ofFn b)).sum = xs.sum := by
  let v := fun i => (xs.get i : ℝ)
  let e := fun i => (if b i then (1:ℝ) else 0) - 1/2
  have hs : rankTest static xs b = (∑ i, e i * v i)^2 := by
    cases static
    · exact (column_objective v e).1
    · exact (column_objective v e).2
  rw [hs,partition_iff,list_weight]
  have ht : (∑ i, xs.get i) = xs.sum := by rw [← List.sum_ofFn,List.ofFn_get]
  rw [← ht]
  have hn := (show (∑ i, if b i then v i else 0) + (∑ i, if b i then (0:ℝ) else v i)
      = (↑(∑ i, xs.get i) : ℝ) by
    rw [← sum_add_distrib,Nat.cast_sum]
    exact sum_congr rfl fun i _ => by cases b i <;> simp [v])
  have hcast : 2*(∑ i, if b i then xs.get i else 0) = ∑ i, xs.get i ↔
      2*(∑ i, if b i then v i else 0) = (↑(∑ i, xs.get i) : ℝ) := by
    simp only [v]
    norm_cast
  rw [hcast]
  constructor <;> intro h <;> linarith

theorem rank_language (static : Bool) (xs : List ℕ) :
    partitionLang xs ↔ rankYes static xs := by
  simp only [partitionLang,splitYes,acceptPair,Bool.false_eq_true,if_false,Bool.true_and,
    decide_eq_true_eq,rankYes,rankTest_iff]
  constructor
  · rintro ⟨hv,ys,hy,he⟩
    obtain ⟨bs,hl,hb⟩ := sublist_mask hy
    obtain ⟨b,hb'⟩ := vector_mask _ _ hl
    exact ⟨hv,b,by rwa [hb',hb]⟩
  · rintro ⟨hv,b,he⟩
    exact ⟨hv,_,subseq_sublist _ _,he⟩

theorem rank_reduction_bits (static : Bool) : Reduces partitionLang (rankYes static) :=
  ⟨_,.prim .copy,rank_language static⟩

theorem rank_in_np (static : Bool) : InNP (rankYes static) :=
  (split_membership false).sameLanguage (rank_language static)

theorem rank_pseudo (static : Bool) : Pseudo (rankYes static) := by
  obtain ⟨v,h,e⟩ := split_pseudo false
  exact ⟨v,h,fun xs => (e xs).trans (rank_language static _)⟩

theorem rank_weak_complete (src : Complete partitionLang) (static : Bool) :
    WeakComplete (rankYes static) :=
  ⟨src.via (rank_reduction_bits static) (rank_in_np static),rank_pseudo static⟩

/-- Optional materialization of the full static matrix. -/
def materializeOuter (xs : List ℕ) := xs.map (fun i => xs.map (fun j => i*j))

theorem materializeOuter_fast : Fast materializeOuter := by
  have h : Fast (fun p : List ℕ × ℕ => p.1.map (fun j => p.2 * j)) :=
    ((Fast.prim .snd).zipOut (.prim .fst)).thenDo (Fast.prim .mul).each
  exact ((Fast.prim .copy).zipOut (.prim .copy)).thenDo h.each

theorem materializeOuter_spec (xs : List ℕ) :
    (materializeOuter xs).map (List.map (Nat.cast : ℕ → ℝ)) =
    List.ofFn fun i => List.ofFn fun j =>
      (binaryColumn xs * (binaryColumn xs).transpose) i j := by
  simp [materializeOuter,binaryColumn,columnBlock,Matrix.mul_apply,← List.map_ofFn,
    Function.comp_def]
  have aux (f : ℕ → List ℝ) : xs.map f = List.ofFn (fun i => f (xs.get i)) := by
    exact (congrArg (List.map f) (List.ofFn_get xs).symm).trans (List.map_ofFn _ _)
  rw [aux]
  congr 1
  funext i
  simpa using List.map_ofFn (f := xs.get) (g := fun x => (xs.get i:ℝ) * x)
end Atlas.Discrepancy.BitModel
