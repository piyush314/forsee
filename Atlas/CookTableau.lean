import Atlas.CookGates
import Mathlib.Data.Fintype.EquivFin

/-! A finite-alphabet, nearest-neighbor computation on a one-sided tape.
The boundary flag distinguishes the left edge. At each time one guess bit
chooses between two deterministic transitions. The output is read at the
origin. The backward dependency cone has radius at most the time bound. -/
namespace Atlas.Discrepancy.BitModel.Cook

structure Alphabet (A : Type) where
  enum : List A
  covers : ∀ a, a ∈ enum
  index : A → ℕ
  inj : Function.Injective index

variable {A : Type}

noncomputable def alphabet (A : Type) [Fintype A] : Alphabet A :=
  ⟨Finset.univ.toList,by simp,fun a => (Fintype.equivFin A a).val,
    fun _ _ h => (Fintype.equivFin A).injective (Fin.ext h)⟩

structure Local (A : Type) where
  start : Bool → Bool → Bool → A
  update : Bool → Bool → A → A → A → A
  read : A → Bool

def initialRow (M : Local A) (x : List Bool) (i : ℕ) : A :=
  M.start (decide (i=0)) (decide (i+1 ≤ x.length)) (x[i]?.getD false)

def history (M : Local A) (x : List Bool) (b : ℕ → Bool) : ℕ → ℕ → A
  | 0 => initialRow M x
  | t+1 => fun i => M.update (decide (i=0)) (b t)
      (history M x b t (i-1)) (history M x b t i) (history M x b t (i+1))

def accepts (M : Local A) (x : List Bool) (T : ℕ) :=
  ∃ b, M.read (history M x b T 0) = true

def cell (E : Alphabet A) (t i : ℕ) (a : A) : Literal :=
  (2*pair t (pair i (E.index a)),true)

def guessed (t : ℕ) (v : Bool) : Literal := (2*t+1,v)

def gate (E : Alphabet A) (M : Local A) (t i : ℕ) (u : Bool) (l a r : A) :=
  imply4 (cell E t (i-1) l) (cell E t i a) (cell E t (i+1) r)
    (guessed t u) (cell E (t+1) i (M.update (decide (i=0)) u l a r))

def localRules (E : Alphabet A) (M : Local A) (t i : ℕ) :=
  [false,true].flatMap fun u => E.enum.flatMap fun l =>
    E.enum.flatMap fun a => E.enum.flatMap fun r => gate E M t i u l a r

def beginRules (E : Alphabet A) (M : Local A) (x : List Bool) (T : ℕ) :=
  (List.range (T+1)).flatMap fun i => requireBit (cell E 0 i (initialRow M x i))

def stepRules (E : Alphabet A) (M : Local A) (T : ℕ) :=
  (List.range T).flatMap fun t =>
    (List.range (T+1)).flatMap fun i => localRules E M t i

def finishRules (E : Alphabet A) (M : Local A) (T : ℕ) :=
  E.enum.flatMap fun a => if M.read a then [] else requireBit (neg (cell E T 0 a))

def tableau (E : Alphabet A) (M : Local A) (x : List Bool) (T : ℕ) :=
  beginRules E M x T ++ stepRules E M T ++ finishRules E M T

theorem propagated (E : Alphabet A) (M : Local A) (t i : ℕ) (v : ℕ → Bool)
    (hv : holds v (localRules E M t i)) (l a r : A)
    (hl : literal (project v) (cell E t (i-1) l))
    (ha : literal (project v) (cell E t i a))
    (hr : literal (project v) (cell E t (i+1) r)) :
    literal (project v) (cell E (t+1) i
      (M.update (decide (i=0)) (project v (2*t+1)) l a r)) := by
  let u := project v (2*t+1)
  have hu : u ∈ [false,true] := by cases u <;> simp
  have g := (holds_flat _ _ _).mp ((holds_flat _ _ _).mp ((holds_flat _ _ _).mp
    ((holds_flat _ _ _).mp hv u hu) l (E.covers _)) a (E.covers _)) r (E.covers _)
  exact imply_sound _ _ _ _ _ _ g hl ha hr rfl

theorem tableau_sound (E : Alphabet A) (M : Local A) (x : List Bool) (T : ℕ)
    (h : threeSAT (tableau E M x T)) : accepts M x T := by
  obtain ⟨v,hv⟩ := h
  change holds v (tableau E M x T) at hv
  rw [tableau,holds_append,holds_append,beginRules,stepRules,finishRules,
    holds_flat,holds_flat,holds_flat] at hv
  let b := fun t => project v (2*t+1)
  have forced (t i : ℕ) (hi : t+i ≤ T) :
      literal (project v) (cell E t i (history M x b t i)) := by
    induction t generalizing i with
    | zero => exact (require_ok _ _).mp (hv.1.1 i (List.mem_range.mpr (by omega)))
    | succ t ih =>
      have q := hv.1.2 t (List.mem_range.mpr (by omega))
      exact propagated E M t i v ((holds_flat _ _ _).mp q i (List.mem_range.mpr (by omega)))
        _ _ _ (ih _ (by omega)) (ih _ (by omega)) (ih _ (by omega))
  refine ⟨b,?_⟩
  have endRule := hv.2 _ (E.covers (history M x b T 0))
  by_contra e
  rw [if_neg e,require_ok,neg_ok] at endRule
  exact endRule (forced T 0 le_rfl)

noncomputable section
open Classical

def bits (E : Alphabet A) (H : ℕ → ℕ → A) (b : ℕ → Bool) (n : ℕ) : Bool :=
  decide ((∃ t i, n = (cell E t i (H t i)).1) ∨ ∃ t, n = 2*t+1 ∧ b t = true)

theorem cell_bits (E : Alphabet A) (H : ℕ → ℕ → A) (b : ℕ → Bool) (t i : ℕ) (a : A) :
    literal (bits E H b) (cell E t i a) ↔ a = H t i := by
  simp only [literal,bits,cell,decide_eq_true_eq]
  constructor
  · rintro (⟨s,j,h⟩ | ⟨s,h,_⟩)
    · obtain ⟨e,g⟩ := pair_inj (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)
      obtain ⟨f,q⟩ := pair_inj g
      exact (E.inj q).trans (by rw [e,f])
    · omega
  · rintro rfl;exact Or.inl ⟨t,i,rfl⟩

theorem choice_bits (E : Alphabet A) (H : ℕ → ℕ → A) (b : ℕ → Bool) (t : ℕ) :
    bits E H b (2*t+1) = b t := by
  apply Bool.eq_iff_iff.mpr
  simp only [bits,cell,decide_eq_true_eq]
  constructor
  · rintro (⟨s,j,h⟩ | ⟨s,h,hb⟩)
    · omega
    · rwa [show t=s by omega]
  · exact fun h => Or.inr ⟨t,rfl,h⟩

theorem valid_gate (E : Alphabet A) (M : Local A) (x : List Bool) (b : ℕ → Bool)
    (t i : ℕ) (u : Bool) (l a r : A) :
    holds (extend (bits E (history M x b) b)) (gate E M t i u l a r) := by
  apply imply_complete
  rw [cell_bits,cell_bits,cell_bits,cell_bits]
  intro hl ha hr hu
  change bits _ _ _ (2*t+1) = u at hu
  rw [choice_bits] at hu
  rw [hl,ha,hr,← hu,history]

theorem tableau_complete (E : Alphabet A) (M : Local A) (x : List Bool) (T : ℕ)
    (h : accepts M x T) : threeSAT (tableau E M x T) := by
  obtain ⟨b,hb⟩ := h
  let v := bits E (history M x b) b
  refine ⟨extend v,?_⟩
  change holds (extend v) (tableau E M x T)
  rw [tableau,holds_append,holds_append,beginRules,stepRules,finishRules,holds_flat,holds_flat,holds_flat]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i _
    rw [require_ok,extend_project,cell_bits];rfl
  · intro t _
    simp only [localRules,holds_flat]
    exact fun i _ u _ l _ a _ r _ => valid_gate E M x b t i u l a r
  · intro a _
    split
    · simp [holds]
    · next h =>
      rw [require_ok,extend_project,neg_ok,cell_bits]
      exact fun e => h (e.symm ▸ hb)

end

theorem tableau_correct (E : Alphabet A) (M : Local A) (x : List Bool) (T : ℕ) :
    accepts M x T ↔ threeSAT (tableau E M x T) :=
  ⟨tableau_complete E M x T,tableau_sound E M x T⟩

end Atlas.Discrepancy.BitModel.Cook
