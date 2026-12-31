import Atlas.CookTableau
import Atlas.ComplexityCosts

/-! Uniform generation of the tableau in the binary program model.
The clock is generated in unary by the syntax of its polynomial. No loop
is indexed by the numerical value of an unrestricted binary input. -/
namespace Atlas.Discrepancy.BitModel.Cook

variable {X A : Type} [Wire X]

theorem fast_lookup {f : X → List Bool} {g : X → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => (f x)[g x]?.getD false) := (hf.zipOut hg).thenDo (.prim .pick)

theorem fast_cases {B : Type} [Wire B] {f : X → Bool} (hf : Fast f)
    (g : X → Bool → B) (ht : Fast (fun x => g x true)) (he : Fast (fun x => g x false)) :
    Fast (fun x => g x (f x)) := by
  convert hf.branchOn ht he using 1
  funext x
  cases h : f x <;> simp

theorem fast_range {p : ℕ → ℕ} (hp : Poly p) :
    Fast (fun x : List Bool => List.range (p x.length)) := by
  have aux : ∃ f : List Bool → List Bool, Fast f ∧ ∀ x, (f x).length = p x.length := by
    induction hp with
    | var => exact ⟨_,.prim .copy,fun _ => rfl⟩
    | const c => exact ⟨_,.fixed (List.replicate c false),by simp⟩
    | plus _ _ a b =>
      obtain ⟨_,hf,ef⟩ := a
      obtain ⟨_,hg,eg⟩ := b
      exact ⟨_,hf.listJoin hg,by simp [ef,eg]⟩
    | times _ _ a b =>
      obtain ⟨f,hf,ef⟩ := a
      obtain ⟨g,hg,eg⟩ := b
      refine ⟨_,fast_flat (g := fun q => g q.1) hf ((Fast.prim .fst).thenDo hg),?_⟩
      intro x
      have h (s : List Bool) : (s.flatMap (fun _ => g x)).length = s.length * (g x).length := by
        induction s with
        | nil => simp
        | cons i l ih => simp [ih,Nat.succ_mul,Nat.add_comm]
      rw [h,ef,eg]
  obtain ⟨f,hf,e⟩ := aux
  convert hf.thenDo (.prim .ranks) using 1
  exact funext fun x => congrArg List.range (e x).symm

theorem fast_cell (E : Alphabet A) {t i : X → ℕ} (ht : Fast t) (hi : Fast i) (a : A) :
    Fast (fun x => cell E (t x) (i x) a) :=
  ((Fast.fixed 2).mul (fast_pair ht (fast_pair hi (.fixed (E.index a))))).zipOut (.fixed true)

theorem fast_choice {t : X → ℕ} (ht : Fast t) (u : Bool) :
    Fast (fun x => guessed (t x) u) :=
  (((Fast.fixed 2).mul ht).add (.fixed 1)).zipOut (.fixed u)

theorem fast_initial (E : Alphabet A) (M : Local A) :
    Fast (fun x : List Bool × ℕ => requireBit (cell E 0 x.2 (initialRow M x.1 x.2))) := by
  have hx : Fast (fun x : List Bool × ℕ => x.1) := .prim .fst
  have hi : Fast (fun x : List Bool × ℕ => x.2) := .prim .snd
  have a (u v : Bool) : Fast (fun x : List Bool × ℕ => requireBit (cell E 0 x.2
      (M.start u v (x.1[x.2]?.getD false)))) := by
    exact fast_cases (fast_lookup hx hi) (fun x w => requireBit (cell E 0 x.2 (M.start u v w)))
      (fast_require (fast_cell E (.fixed 0) hi _)) (fast_require (fast_cell E (.fixed 0) hi _))
  have b (u : Bool) : Fast (fun x : List Bool × ℕ => requireBit (cell E 0 x.2
      (M.start u (decide (x.2+1 ≤ x.1.length)) (x.1[x.2]?.getD false)))) :=
    fast_cases ((hi.add (.fixed 1)).compare hx.length)
      (fun x v => requireBit (cell E 0 x.2 (M.start u v (x.1[x.2]?.getD false)))) (a u true) (a u false)
  exact fast_cases (hi.same (.fixed 0)) (fun x u => requireBit (cell E 0 x.2
    (M.start u (decide (x.2+1 ≤ x.1.length)) (x.1[x.2]?.getD false)))) (b true) (b false)

theorem fast_local (E : Alphabet A) (M : Local A) {t i : X → ℕ} (ht : Fast t) (hi : Fast i) :
    Fast (fun x => localRules E M (t x) (i x)) := by
  unfold localRules
  apply fast_fixed;intro u
  apply fast_fixed;intro l
  apply fast_fixed;intro a
  apply fast_fixed;intro r
  apply fast_imply (fast_cell E ht (hi.sub (.fixed 1)) l) (fast_cell E ht hi a)
    (fast_cell E ht (hi.add (.fixed 1)) r) (fast_choice ht u)
  exact fast_cases (hi.same (.fixed 0))
    (fun x b => cell E (t x+1) (i x) (M.update b u l a r))
    (fast_cell E (ht.add (.fixed 1)) hi _) (fast_cell E (ht.add (.fixed 1)) hi _)

theorem tableau_fast (E : Alphabet A) (M : Local A) {p : ℕ → ℕ} (hp : Poly p) :
    Fast (fun x : List Bool => tableau E M x (p x.length)) := by
  have h := fast_range hp
  have h' := fast_range (hp.plus (.const 1))
  have hi : Fast (fun x : List Bool => beginRules E M x (p x.length)) := fast_flat h' (fast_initial E M)
  have hs : Fast (fun x : List Bool => stepRules E M (p x.length)) := by
    refine fast_flat (g := fun q => (List.range (p q.1.length + 1)).flatMap
      (fun i => localRules E M q.2 i)) h ?_
    have hq : Fast (fun q : List Bool × ℕ => q.1) := .prim .fst
    have ht : Fast (fun u : (List Bool × ℕ) × ℕ => u.1) := .prim .fst
    have hi' : Fast (fun u : (List Bool × ℕ) × ℕ => u.2) := .prim .snd
    exact fast_flat (hq.thenDo h') (fast_local E M ht.out₂ hi')
  have hf : Fast (fun x : List Bool => finishRules E M (p x.length)) := by
    have hp' : Fast (fun x : List Bool => p x.length) := by
      simpa only [List.length_range] using h.length
    unfold finishRules
    apply fast_fixed
    intro a
    cases e : M.read a
    · simp only [Bool.false_eq_true,if_false]
      exact fast_require ((fast_cell E hp' (.fixed 0) a).thenDo fast_neg)
    exact .fixed []
  exact (hi.listJoin hs).listJoin hf

/-- Languages of a finite-state local verifier, with a polynomial horizon
and one nondeterministic bit per step. -/
def LocalNP (L : List Bool → Prop) :=
  ∃ (A : Type) (_ : Alphabet A) (M : Local A) (p : ℕ → ℕ),
    Poly p ∧ ∀ x, L x ↔ accepts M x (p x.length)

theorem local_reduction {L : List Bool → Prop} (h : LocalNP L) : Reduces L threeSAT := by
  obtain ⟨_,E,M,p,hp,h⟩ := h
  exact ⟨_,tableau_fast E M hp,fun x => (h x).trans (tableau_correct _ _ _ _)⟩

end Atlas.Discrepancy.BitModel.Cook
