import Atlas.CookMachine
import Atlas.PartitionCost
import Atlas.SATVerifier
import Atlas.ComplexityOptimization
import Atlas.ComplexityObjectives

/-! Hardness from arbitrary polynomial-time binary-branching nondeterministic
tape computations, with the same typed binary reduction language used in
the earlier transfer lemmas. The old Hard quantifies over all abstract
Wire types and all typed verifiers. We keep that different statement
separate. No source-hardness premise occurs below. -/
namespace Atlas.Discrepancy.BitModel
open Cook
variable {A B : Type} [Wire A] [Wire B]

def MachineHard (L : A → Prop) : Prop :=
  ∀ M : List Bool → Prop, MachineNP M → Reduces M L

def MachineStrong (L : A → Prop) (dimension : A → ℕ) (bounded : A → ℕ → Prop) : Prop :=
  ∃ p, Poly p ∧ ∀ M : List Bool → Prop, MachineNP M →
    ∃ f : List Bool → A, Fast f ∧ (∀ x, M x ↔ L (f x)) ∧
      ∀ x, bounded (f x) (p (dimension (f x)))

theorem MachineHard.transfer {L : A → Prop} {N : B → Prop} (h : MachineHard L)
    (r : Reduces L N) : MachineHard N := fun M hm => (h M hm).trans r

theorem MachineHard.binary_bound {L : A → Prop} (h : MachineHard L)
    {M : List Bool → Prop} (hm : MachineNP M) :
    ∃ f : List Bool → A, ∃ t p, Runs f t ∧ Poly p ∧
      ∀ x, (M x ↔ L (f x)) ∧ t x + width (f x) ≤ p x.length := by
  obtain ⟨f,t,p,ht,hp,e⟩ := (h M hm).clock
  refine ⟨f,t,_,ht,hp.subst (((Poly.const 2).times .var).plus (.const 1)),?_⟩
  intro x
  simpa only [width_mask] using e x

theorem MachineHard.bounded_transfer {L : A → Prop} {N : B → Prop}
    {dim : B → ℕ} {bd : B → ℕ → Prop} {p : ℕ → ℕ} {f : A → B}
    (h : MachineHard L) (hp : Poly p) (hf : Fast f) (e : ∀ x, L x ↔ N (f x))
    (hb : ∀ x, bd (f x) (p (dim (f x)))) : MachineStrong N dim bd := by
  refine ⟨p,hp,fun M hm => ?_⟩
  obtain ⟨g,hg,eq⟩ := h M hm
  exact ⟨_,hg.thenDo hf,fun x => (eq x).trans (e _),fun _ => hb _⟩

theorem MachineStrong.toHard {L : A → Prop} {d : A → ℕ} {b : A → ℕ → Prop}
    (h : MachineStrong L d b) : MachineHard L := by
  obtain ⟨_,_,h⟩ := h
  intro M hm
  obtain ⟨f,hf,e,_⟩ := h M hm
  exact ⟨f,hf,e⟩

theorem threeSAT_hard : MachineHard threeSAT := fun _ h => cook_levin h

theorem partition_hard : MachineHard partitionLang :=
  threeSAT_hard.transfer sat_reduces_partition

theorem maxcut_hard : MachineHard cutLang :=
  threeSAT_hard.transfer sat_reduces_cut

/-- Every machine language has a polynomial typed verifier. Its certificate
may be taken to be the cut of the graph constructed from the tableau. -/
theorem machine_verifier {M : List Bool → Prop} (hm : MachineNP M) : InNP M :=
  InNP.pullback_of_sound (maxcut_hard M hm) Poly.var simpleVerifier_fast
    simpleVerifier_complete simpleVerifier_sound

theorem partition_classification :
    InNP partitionLang ∧ MachineHard partitionLang ∧ Pseudo partitionLang :=
  ⟨split_membership false,partition_hard,split_pseudo false⟩

theorem maxcut_classification : InNP cutLang ∧ MachineHard cutLang :=
  ⟨source_cut_membership,maxcut_hard⟩

theorem rank_one_classification (static : Bool) :
    InNP (rankYes static) ∧ MachineHard (rankYes static) ∧ Pseudo (rankYes static) :=
  ⟨rank_in_np static,partition_hard.transfer (rank_reduction_bits static),rank_pseudo static⟩

theorem graph_classification (static : Bool) :
    InNP (graphRounding static) ∧ MachineStrong (graphRounding static) graphDim graphBounded :=
  ⟨graph_in_np static,maxcut_hard.bounded_transfer graphPoly_poly graphMap_fast
    (fun g => (graphMap_spec g).trans (graph_equivalence static _)) graphMap_bounded⟩

theorem static_classification : InNP StaticYes ∧ MachineStrong StaticYes matrixDim boundedPSD :=
  ⟨static_membership,maxcut_hard.bounded_transfer graphPoly_poly
    (graphMap_fast.thenDo printQ_fast) static_reduction_bits printQ_bound⟩

theorem dynamic_classification : InNP DynamicYes ∧ MachineStrong DynamicYes matrixDim boundedBinary :=
  ⟨dynamic_membership,maxcut_hard.bounded_transfer graphPoly_poly
    (graphMap_fast.thenDo printH_fast) dynamic_reduction_bits printH_bound⟩

theorem psd_classification :
    PromiseNP PSDInput PSDYes ∧ MachineStrong PSDYes matrixDim boundedPSD :=
  ⟨psd_promise_np,maxcut_hard.bounded_transfer graphPoly_poly
    (graphMap_fast.thenDo printQ_fast) psd_reduction printQ_bound⟩

theorem gram_classification : InNP GramYes ∧ MachineStrong GramYes matrixDim boundedBinary :=
  ⟨dynamic_membership.sameLanguage gram_language,
    maxcut_hard.bounded_transfer graphPoly_poly (graphMap_fast.thenDo printH_fast)
      (fun g => (dynamic_reduction_bits g).trans (gram_language _)) printH_bound⟩

end Atlas.Discrepancy.BitModel

namespace Atlas.Preconditioning
open Atlas.Discrepancy.BitModel

theorem balanced_classification :
    InNP balancedThreshold ∧ MachineHard balancedThreshold ∧ Pseudo balancedThreshold :=
  ⟨balanced_in_np,partition_hard.transfer balanced_reduction_bits,balanced_pseudo⟩

theorem exact_slice_machine (opt : List ℕ → ℕ)
    (hop : ∀ xs, validItems xs = true → 2 ∣ xs.length →
      IsLeast {v | ∃ ys : List ℕ, ys.Sublist xs ∧ 2*ys.length = xs.length ∧ sliceScore xs ys = v}
        (opt xs)) :
    MachineHard (fun xs => validItems xs = true ∧ opt xs ≤ xs.sum^2) := by
  refine partition_hard.transfer ⟨paddedCode,paddedCode_fast,fun xs => ?_⟩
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

theorem optimizer_decides_machine (solve : List ℕ → List ℕ) (hf : Fast solve)
    (hs : ∀ xs, validItems xs = true → 2 ∣ xs.length →
      (solve xs).Sublist xs ∧ 2*(solve xs).length = xs.length ∧
      ∀ ys : List ℕ, ys.Sublist xs → 2*ys.length = xs.length →
        sliceScore xs (solve xs) ≤ sliceScore xs ys)
    (M : List Bool → Prop) (hm : Cook.MachineNP M) : DecidesInP M := by
  let opt := fun xs => sliceScore xs (solve xs)
  have ho (xs : List ℕ) (h : validItems xs = true) (he : 2 ∣ xs.length) :
      IsLeast {v | ∃ ys : List ℕ, ys.Sublist xs ∧ 2*ys.length = xs.length ∧ sliceScore xs ys = v}
        (opt xs) := by
    obtain ⟨h₁,h₂,h₃⟩ := hs xs h he
    exact ⟨⟨solve xs,h₁,h₂,rfl⟩,fun _ ⟨ys,hy,hl,heq⟩ => (h₃ ys hy hl).trans_eq heq⟩
  have hd : DecidesInP (fun xs => validItems xs = true ∧ opt xs ≤ xs.sum^2) := by
    have s : Fast (fun xs : List ℕ => xs.sum) := .prim .sum
    exact ⟨_,validItems_fast.both ((solve_score_fast solve hf).compare (s.mul s)),
      fun xs => by simp [opt,sq]⟩
  exact hd.pullback (exact_slice_machine opt ho M hm)

end Atlas.Preconditioning
