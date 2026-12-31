import Atlas.CutHard

/-! NP verification under polynomial reductions. A reduction changes the
certificate budget. An explicit test on the output size handles a general
verifier whenever that size can be computed in the instruction set.
Without a size primitive, it suffices to use a verifier that is sound
regardless of the certificate length. The graph verifier has this property
because it requires exactly one bit per vertex. -/
namespace Atlas.Discrepancy.BitModel
variable {A B : Type} [Wire A] [Wire B]

theorem Poly.fast {p : ℕ → ℕ} (hp : Poly p) : Fast p := by
  induction hp with
  | var => exact .prim .copy
  | const c => exact .fixed c
  | plus _ _ a b => exact a.add b
  | times _ _ a b => exact a.mul b

theorem InNP.pullback_of_sound {L : A → Prop} {M : B → Prop} (r : Reduces L M)
    {p : ℕ → ℕ} {v : B × List Bool → Bool} (hp : Poly p) (hv : Fast v)
    (complete : ∀ y, M y → ∃ b : List Bool, b.length ≤ p (width y) ∧ v (y,b) = true)
    (sound : ∀ y b, v (y,b) = true → M y) : InNP L := by
  obtain ⟨f,hf,eq⟩ := r
  obtain ⟨t,q,_,hq,hb⟩ := hf.bit_bound
  have hi : Fast (fun x : A × List Bool => x) := .prim .copy
  refine ⟨_,_,hp.subst hq,((hi.out₁.thenDo hf).zipOut hi.out₂).thenDo hv,fun x => ?_⟩
  rw [eq]
  constructor
  · intro h
    obtain ⟨b,bl,e⟩ := complete _ h
    exact ⟨b,bl.trans (hp.mono ((Nat.le_add_left _ _).trans (hb x))),e⟩
  rintro ⟨b,_,e⟩
  exact sound _ b e

theorem InNP.pullback {L : A → Prop} {M : B → Prop} (h : InNP M)
    (r : Reduces L M) (hw : Fast (fun y : B => width y)) : InNP L := by
  obtain ⟨p,v,hp,hv,he⟩ := h
  have hi : Fast (fun x : B × List Bool => x) := .prim .copy
  apply InNP.pullback_of_sound r hp
    ((hi.out₂.length.compare ((hi.out₁.thenDo hw).thenDo hp.fast)).both hv)
  · intro y h
    obtain ⟨b,bs,e⟩ := (he y).mp h
    refine ⟨b,bs,?_⟩
    rw [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨bs,e⟩
  intro y b e
  rw [Bool.and_eq_true] at e
  obtain ⟨bs,vb⟩ := e
  exact (he y).mpr ⟨b,of_decide_eq_true bs,vb⟩

def simpleVerifier (x : GraphData × List Bool) := smallGraph x.1 && checkCut x

theorem simpleVerifier_fast : Fast simpleVerifier :=
  ((Fast.prim .fst).thenDo smallGraph_fast).both checkCut_fast

theorem simpleVerifier_sound (g : GraphData) (bs : List Bool)
    (h : simpleVerifier (g,bs) = true) : cutLang g := by
  simp only [simpleVerifier,checkCut,Bool.and_eq_true,graphCheck_iff,decide_eq_true_eq] at h
  obtain ⟨valid,⟨simple,len⟩,bound⟩ := h
  obtain ⟨b,rfl⟩ := vector_mask _ _ len
  rw [edges_sum simple] at bound
  exact ⟨valid,simple,b,bound⟩

theorem simpleVerifier_complete (g : GraphData) (h : cutLang g) :
    ∃ bs : List Bool, bs.length ≤ width g ∧ simpleVerifier (g,bs) = true := by
  obtain ⟨valid,simple,b,bound⟩ := h
  refine ⟨List.ofFn b,?_,?_⟩
  · rw [List.length_ofFn]
    exact (width_len g.1).trans (by change width g.1 ≤ width (g.1,g.2);rw [width_pair];omega)
  simp only [simpleVerifier,checkCut,Bool.and_eq_true,graphCheck_iff,decide_eq_true_eq,
    List.length_ofFn,edges_sum simple]
  exact ⟨valid,⟨simple,trivial⟩,bound⟩

theorem threeSAT_in_np : InNP threeSAT :=
  InNP.pullback_of_sound sat_reduces_cut Poly.var simpleVerifier_fast
    simpleVerifier_complete simpleVerifier_sound

end Atlas.Discrepancy.BitModel
