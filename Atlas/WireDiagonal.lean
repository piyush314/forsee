import Atlas.SourceHardness
import Mathlib.Data.Countable.Basic

/-! Arbitrary prefix-free representations are not uniformly machine readable.
The counterexample uses only valid inputs and two extra bits in one field. -/
namespace Atlas.Discrepancy.BitModel.Boundary
open Cook

variable {Q Γ : Type}

def translate (M : Machine Q Γ) {R Δ : Type} (e : Q ≃ R) (f : Γ ≃ Δ) : Machine R Δ where
  start := e M.start
  input := f ∘ M.input
  blank := f M.blank
  final := M.final ∘ e.symm
  step q a b :=
    let z := M.step (e.symm q) (f.symm a) b
    (e z.1, f z.2.1, z.2.2)

def changeConfig {R Δ : Type} (e : Q ≃ R) (f : Γ ≃ Δ) (c : Config Q Γ) : Config R Δ :=
  ⟨e c.q, c.pos, f ∘ c.tape⟩

theorem translate_run (M : Machine Q Γ) {R Δ : Type} (e : Q ≃ R) (f : Γ ≃ Δ)
    (x : List Bool) (b : ℕ → Bool) (t : ℕ) :
    run (translate M e f) x b t = changeConfig e f (run M x b t) := by
  induction t with
  | zero =>
    simp only [run,changeConfig,translate]
    congr 1
    funext i
    simp only [inputAt,translate,Function.comp_apply]
    split <;> rfl
  | succ t ih =>
    rw [run,ih,run]
    simp only [advanceTape,changeConfig,translate,Function.comp_apply,Equiv.symm_apply_apply]
    congr 1
    funext i
    simp only [Function.comp_apply]
    split <;> rfl

abbrev Code := Σ m : ℕ, Σ n : ℕ, Machine (Fin m) (Fin n)

def eventually (c : Code) (x : List Bool) :=
  ∃ (b : ℕ → Bool) (t : ℕ), c.2.2.final (run c.2.2 x b t).q = true

theorem machine_code {L : List Bool → Prop} (h : MachineNP L) :
    ∃ c : Code, ∀ x, L x ↔ eventually c x := by
  obtain ⟨Q,Γ,q,g,M,p,_,yes,no⟩ := h
  letI : Fintype Q := q
  letI : Fintype Γ := g
  let e := Fintype.equivFin Q
  let f := Fintype.equivFin Γ
  refine ⟨⟨_,_,translate M e f⟩,fun x => ?_⟩
  change L x ↔ ∃ b t, (translate M e f).final (run (translate M e f) x b t).q = true
  simp only [translate_run]
  simp only [changeConfig,translate,Function.comp_apply,Equiv.symm_apply_apply]
  exact ⟨fun hx => by obtain ⟨b,t,_,a⟩ := yes x hx;exact ⟨b,t,a⟩,
    by rintro ⟨b,t,hb⟩;exact no x b t hb⟩

instance motionCount : Countable Motion := by
  refine Function.Injective.countable (f := fun a : Motion =>
    match a with | .east => 0 | .west => 1 | .stay => (2 : ℕ)) ?_
  intro a b
  cases a <;> cases b <;> decide

instance machineCount [Fintype Q] [Fintype Γ] : Countable (Machine Q Γ) := by
  refine Function.Injective.countable
    (f := fun M : Machine Q Γ => (M.start,M.input,M.blank,M.step,M.final)) ?_
  rintro ⟨a,b,c,d,e⟩ ⟨u,v,w,s,t⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

noncomputable def number : Code ↪ ℕ := Classical.choice (nonempty_embedding_nat Code)

def probe (n : ℕ) : List Bool := Wire.encode n ++ [true,false,false]
def contrary (n : ℕ) := ¬ ∃ c : Code, number c = n ∧ eventually c (probe n)

theorem no_recognizer (c : Code) :
    ¬ ∀ n : ℕ, contrary n ↔ eventually c (probe n) := by
  intro h
  have hc : contrary (number c) := by
    rintro ⟨d,hd,ok⟩
    obtain rfl := number.injective hd
    exact (h _).mpr ok ⟨_,rfl,ok⟩
  exact hc ⟨c,rfl,(h _).mp hc⟩

end Atlas.Discrepancy.BitModel.Boundary
