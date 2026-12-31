import Atlas.ComplexityRank

/-! Theorem 5.2 on graph inputs. A simple graph is given by an explicit
vertex list and an edge list in increasing endpoint order. A signed integer
is a pair of binary naturals with value equal to their difference.
The MAX-CUT source uses just thresholds in [0,|E|]. -/
namespace Atlas.Discrepancy.BitModel
open Finset
variable {A B D : Type} [Wire A] [Wire B] [Wire D]

/-- Strong hardness records a single polynomial in the combinatorial size
of the *output*. Every reduction lands in the indicated bounded family,
also on rejected source instances. -/
def StrongHard (L : A → Prop) (dim : A → ℕ) (bounded : A → ℕ → Prop) :=
  ∃ p, Poly p ∧ ∀ {X : Type} [Wire X] (M : X → Prop), InNP M →
    ∃ f : X → A, Fast f ∧ (∀ x, M x ↔ L (f x)) ∧ ∀ x, bounded (f x) (p (dim (f x)))

theorem strong_from {S : A → Prop} {L : B → Prop} {dim : B → ℕ} {bd : B → ℕ → Prop}
    {p : ℕ → ℕ} {f : A → B} (hs : Hard S) (hp : Poly p) (hf : Fast f)
    (he : ∀ x, S x ↔ L (f x)) (hb : ∀ x, bd (f x) (p (dim (f x)))) :
    StrongHard L dim bd := by
  refine ⟨_,hp,?_⟩
  intro X _ M hM
  obtain ⟨g,hg,eq⟩ := hs M hM
  exact ⟨_,hg.thenDo hf,fun x => (eq x).trans (he _),fun x => hb _⟩

theorem StrongHard.hard {L : A → Prop} {dim : A → ℕ} {bd : A → ℕ → Prop}
    (h : StrongHard L dim bd) : Hard L := by
  intro X _ M hM
  obtain ⟨_,_,hr⟩ := h
  obtain ⟨f,hf,he,_⟩ := hr M hM
  exact ⟨f,hf,he⟩

theorem Fast.pickAt {f : A → List Bool} {g : A → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => (f x)[g x]?.getD false) := (hf.zipOut hg).thenDo (.prim .pick)

theorem Fast.ltNat {f g : A → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => decide (f x + 1 ≤ g x)) := (hf.add (.fixed 1)).compare hg

theorem Fast.every {f : A × B → Bool} (hf : Fast f) :
    Fast (fun x : A × List B => x.2.all (fun b => f (x.1,b))) := by
  convert hf.each.thenDo (.prim .all) using 1
  funext x
  simp

theorem sum_by_index {X Y : Type} [AddCommMonoid Y] (xs : List X) (f : X → Y) :
    (xs.map f).sum = ∑ i, f (xs.get i) := by
  exact (congrArg (fun s => (s.map f).sum) (List.ofFn_get xs).symm).trans
    ((congrArg List.sum (List.map_ofFn _ _)).trans List.sum_ofFn)

abbrev EdgeCode := ℕ × ℕ
abbrev GraphData := List Bool × List EdgeCode × (ℕ × ℕ)

def graphDim (g : GraphData) := g.1.length
def edgesOf (g : GraphData) := g.2.1
def signedCut (g : GraphData) := g.2.2
def SimpleCode (g : GraphData) :=
  (edgesOf g).Nodup ∧ ∀ e ∈ edgesOf g, e.1 < e.2 ∧ e.2 < graphDim g

def graphCheck (g : GraphData) :=
  decide ((edgesOf g).dedup = edgesOf g) &&
    (edgesOf g).all (fun e => decide (e.1+1 ≤ e.2) && decide (e.2+1 ≤ graphDim g))

theorem graphCheck_fast : Fast graphCheck := by
  have hg : Fast (fun g : GraphData => g) := .prim .copy
  have he : Fast edgesOf := hg.out₂.out₁
  have hp : Fast (fun x : ℕ × EdgeCode => x) := .prim .copy
  exact ((he.thenDo (.prim .distinct)).same he).both
    ((hg.out₁.length.zipOut he).thenDo
      ((hp.out₂.out₁.ltNat hp.out₂.out₂).both (hp.out₂.out₂.ltNat hp.out₁)).every)

theorem graphCheck_iff (g : GraphData) : graphCheck g = true ↔ SimpleCode g := by
  simp [graphCheck,SimpleCode,List.dedup_eq_self,List.all_eq_true,Nat.succ_le_iff]

theorem edge_limit {g : GraphData} (h : SimpleCode g) :
    (edgesOf g).length ≤ graphDim g * graphDim g := by
  have hs : (edgesOf g).toFinset ⊆ range (graphDim g) ×ˢ range (graphDim g) := by
    intro e he
    obtain ⟨hu,hv⟩ := h.2 e (List.mem_toFinset.mp he)
    exact mem_product.mpr ⟨mem_range.mpr (hu.trans hv),mem_range.mpr hv⟩
  simpa only [List.toFinset_card_of_nodup h.1,card_product,card_range] using card_le_card hs

def fromV {g : GraphData} (h : SimpleCode g) (e : Fin (edgesOf g).length) : Fin (graphDim g) :=
  ⟨((edgesOf g).get e).1, by
    obtain ⟨a,b⟩ := h.2 _ (List.get_mem _ e)
    exact a.trans b⟩
def toV {g : GraphData} (h : SimpleCode g) (e : Fin (edgesOf g).length) : Fin (graphDim g) :=
  ⟨((edgesOf g).get e).2, (h.2 _ (List.get_mem _ e)).2⟩

theorem separate_ends {g : GraphData} (h : SimpleCode g) (e : Fin (edgesOf g).length) :
    fromV h e ≠ toV h e :=
  fun eq => (h.2 _ (List.get_mem _ e)).1.ne (congrArg Fin.val eq)

def cutExists (g : GraphData) := ∃ h : SimpleCode g, ∃ b : Fin (graphDim g) → Bool,
  (signedCut g).1 ≤ cutSize (fromV h) (toV h) b + (signedCut g).2

noncomputable def graphTarget (g : GraphData) : ℝ :=
  ((edgesOf g).length : ℝ) - ((signedCut g).1 - (signedCut g).2 : ℝ)

def graphRounding (static : Bool) (g : GraphData) :=
  ∃ h : SimpleCode g, ∃ b : Fin (graphDim g) → Bool,
    let e := fun i => signError (b i)
    (if static then quad (signless (fromV h) (toV h)) e
      else loss (incidenceBlock (fromV h) (toV h)) 0 e) ≤ graphTarget g

theorem graph_equivalence (static : Bool) (g : GraphData) :
    cutExists g ↔ graphRounding static g := by
  apply exists_congr
  intro h
  apply exists_congr
  intro b
  let C := (signedCut g).1 - (signedCut g).2
  have he : ((signedCut g).1 ≤ cutSize (fromV h) (toV h) b + (signedCut g).2) ↔
      C ≤ cutSize (fromV h) (toV h) b := by unfold C;omega
  rw [he]
  have ht := maxcut_tests (fromV h) (toV h) b C
  simp only [Fintype.card_fin] at ht
  by_cases hp : (signedCut g).2 ≤ (signedCut g).1
  · have ht' : graphTarget g = ((edgesOf g).length : ℝ) - C := by
      rw [graphTarget,show (C : ℝ) = _ from Nat.cast_sub hp]
    rw [ht']
    cases static
    · exact ht.2.symm
    · exact ht.1.symm
  · have hc : C ≤ cutSize (fromV h) (toV h) b := by unfold C;omega
    have ht' : ((edgesOf g).length : ℝ) - C ≤ graphTarget g := by
      unfold graphTarget
      have : ((signedCut g).1 : ℝ) < (signedCut g).2 := by exact_mod_cast lt_of_not_ge hp
      linarith [Nat.cast_nonneg (α := ℝ) C]
    exact iff_of_true hc (by cases static;exact (ht.2.mpr hc).trans ht';exact (ht.1.mpr hc).trans ht')

def crossed (b : List Bool) (e : EdgeCode) : ℕ :=
  if decide (b[e.1]?.getD false = b[e.2]?.getD false) then 0 else 1

def checkCut (x : GraphData × List Bool) :=
  graphCheck x.1 && decide (x.2.length = graphDim x.1) &&
    decide ((signedCut x.1).1 ≤ ((edgesOf x.1).map (crossed x.2)).sum + (signedCut x.1).2)

theorem checkCut_fast : Fast checkCut := by
  have hf : Fast (fun x : List Bool × EdgeCode => x) := .prim .copy
  have h : Fast (fun x : List Bool × EdgeCode => crossed x.1 x.2) :=
    ((hf.out₁.pickAt hf.out₂.out₁).same (hf.out₁.pickAt hf.out₂.out₂)).branchOn (.fixed 0) (.fixed 1)
  have hg : Fast (fun x : GraphData × List Bool => x) := .prim .copy
  exact ((hg.out₁.thenDo graphCheck_fast).both (hg.out₂.length.same hg.out₁.out₁.length)).both
    (hg.out₁.out₂.out₂.out₁.compare
      (((hg.out₂.zipOut hg.out₁.out₂.out₁).thenDo h.each).sumOf.add hg.out₁.out₂.out₂.out₂))

theorem edges_sum {g : GraphData} (h : SimpleCode g) (b : Fin (graphDim g) → Bool) :
    ((edgesOf g).map (crossed (List.ofFn b))).sum = cutSize (fromV h) (toV h) b := by
  rw [sum_by_index,cutSize,← Nat.cast_id (Finset.card _),← sum_boole]
  apply sum_congr rfl
  intro e _
  have hb := (toV h e).isLt
  have ha := (fromV h e).isLt
  simp only [toV,fromV,List.get_eq_getElem] at hb ha
  simp [crossed,List.getElem?_ofFn,ha,hb,fromV,toV,ite_not]

theorem cut_in_np : InNP cutExists := by
  refine ⟨_,_,.var,checkCut_fast,fun g => ?_⟩
  simp only [checkCut,Bool.and_eq_true,decide_eq_true_eq,graphCheck_iff]
  constructor
  · rintro ⟨h,b,he⟩
    refine ⟨List.ofFn b,?_,⟨h,List.length_ofFn⟩,by rwa [edges_sum h]⟩
    rw [List.length_ofFn]
    exact (width_len g.1).trans (by change width g.1 ≤ width (g.1,g.2);rw [width_pair];omega)
  · rintro ⟨bs,_,⟨h,hl⟩,he⟩
    obtain ⟨b,rfl⟩ := vector_mask _ _ hl
    rw [edges_sum h] at he
    exact ⟨h,b,he⟩

def smallGraph (g : GraphData) :=
  graphCheck g && decide ((signedCut g).1 ≤ (edgesOf g).length) && decide ((signedCut g).2 = 0)

theorem smallGraph_fast : Fast smallGraph := by
  have hg : Fast (fun g : GraphData => g) := .prim .copy
  exact (graphCheck_fast.both (hg.out₂.out₂.out₁.compare hg.out₂.out₁.length)).both
    (hg.out₂.out₂.out₂.same (.fixed 0))

/-- Standard simple, unweighted MAX-CUT with a natural target in [0,m]. -/
def cutLang (g : GraphData) := smallGraph g = true ∧ cutExists g

def noGraph : GraphData := ([], [], 1, 0)

def graphMap (g : GraphData) := if smallGraph g then g else noGraph

theorem graphMap_fast : Fast graphMap := smallGraph_fast.branchOn (.prim .copy) (.fixed noGraph)

theorem graphMap_spec (g : GraphData) : cutLang g ↔ cutExists (graphMap g) := by
  by_cases h : smallGraph g = true
  · simp [graphMap,h,cutLang]
  · rw [graphMap,if_neg h]
    simp only [cutLang,h,Bool.false_eq_true,false_and,false_iff]
    rintro ⟨hv,b,he⟩
    have hl : cutSize (fromV hv) (toV hv) b ≤ 0 := by
      exact (card_le_univ _).trans (by rw [Fintype.card_fin]; exact le_rfl)
    change 1 ≤ _ + 0 at he
    omega

theorem graphMap_valid (g : GraphData) :
    SimpleCode (graphMap g) ∧ (signedCut (graphMap g)).2 = 0 ∧
    (signedCut (graphMap g)).1 ≤ (edgesOf (graphMap g)).length + 1 := by
  unfold graphMap
  split
  · rename_i h
    simp only [smallGraph,Bool.and_eq_true,graphCheck_iff,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.2,h.1.2.trans (Nat.le_add_right _ _)⟩
  · simp [SimpleCode,noGraph,signedCut,edgesOf]

def graphBounded (g : GraphData) (m : ℕ) :=
  ∃ h : SimpleCode g, (edgesOf g).length ≤ m ∧ (signedCut g).1 ≤ m ∧ (signedCut g).2 ≤ m ∧
    |graphTarget g| ≤ (m : ℝ) ∧
    (signless (fromV h) (toV h)).PosSemidef ∧
    (∀ i j, ∃ n : ℕ, n ≤ m ∧ signless (fromV h) (toV h) i j = (n : ℝ)) ∧
    (∀ i j, incidenceBlock (fromV h) (toV h) i j = 0 ∨ incidenceBlock (fromV h) (toV h) i j = 1)

def graphPoly (n : ℕ) := n*n+1

theorem graphPoly_poly : Poly graphPoly := (Poly.var.times .var).plus (.const 1)

theorem graphMap_bounded (g : GraphData) :
    graphBounded (graphMap g) (graphPoly (graphDim (graphMap g))) := by
  obtain ⟨h,hz,hl⟩ := graphMap_valid g
  have hm := edge_limit h
  unfold graphPoly
  refine ⟨h,by omega,by omega,by omega,?_,signless_psd _ _,?_,incidence_binary _ _ (separate_ends h)⟩
  · unfold graphTarget
    rw [hz,Nat.cast_zero,sub_zero,abs_le]
    have h₁ : ((edgesOf (graphMap g)).length : ℝ) ≤
        (graphDim (graphMap g) * graphDim (graphMap g) + 1 : ℕ) := by exact_mod_cast (by omega :
          (edgesOf (graphMap g)).length ≤ graphDim (graphMap g) * graphDim (graphMap g) + 1)
    have h₂ : ((signedCut (graphMap g)).1 : ℝ) ≤
        (graphDim (graphMap g) * graphDim (graphMap g) + 1 : ℕ) := by exact_mod_cast (by omega :
          (signedCut (graphMap g)).1 ≤ graphDim (graphMap g) * graphDim (graphMap g) + 1)
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (signedCut (graphMap g)).1,
      Nat.cast_nonneg (α := ℝ) (edgesOf (graphMap g)).length]
  · intro i j
    obtain ⟨n,hn,he⟩ := signless_entry _ _ (separate_ends h) i j
    rw [Fintype.card_fin] at hn
    exact ⟨n,by omega,he⟩

theorem graph_in_np (static : Bool) : InNP (graphRounding static) :=
  cut_in_np.sameLanguage (graph_equivalence static)

theorem graph_reduction_bits (static : Bool) : Reduces cutLang (graphRounding static) :=
  ⟨_,graphMap_fast,fun g => (graphMap_spec g).trans (graph_equivalence static _)⟩

theorem graph_strong_complete (src : Complete cutLang) (static : Bool) :
    InNP (graphRounding static) ∧ StrongHard (graphRounding static) graphDim graphBounded :=
  ⟨graph_in_np static, strong_from src.2 graphPoly_poly graphMap_fast
    (fun g => (graphMap_spec g).trans (graph_equivalence static _)) graphMap_bounded⟩
end Atlas.Discrepancy.BitModel
