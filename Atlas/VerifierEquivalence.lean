import Atlas.ReplayCost

/-! A typed normal form for machine NP on binary inputs. A certificate drives
a fold over a finite state and two lists. Push, replace and pop are the only
permitted local changes. No machine or time predicate occurs in the syntax of
the fold. A yes input has a short certificate. Soundness covers all lengths. -/
namespace Atlas.Discrepancy.BitModel.Replay
open Cook

structure Reader (Q Γ : Type) where
  init : Q
  load : Bool → Γ
  pad : Γ
  rule : Q → Γ → Bool → Q × Γ × Option Bool
  yes : Q → Bool

variable {Q Γ : Type}

def tick (R : Reader Q Γ) (b : Bool) (s : Snapshot Q Γ) : Snapshot Q Γ :=
  let l := s.2.1
  let r := s.2.2
  let z := R.rule s.1 (r.headD R.pad) b
  let u := z.2.1 :: r.tail
  (z.1, match z.2.2 with
        | some true => (z.2.1::l, r.tail)
        | some false => if l.length = 0 then (l,u) else (l.tail, l.headD R.pad::u)
        | none => (l,u))

def verify (R : Reader Q Γ) (z : List Bool × List Bool) :=
  R.yes (z.2.foldr (tick R) (R.init,[],z.1.map R.load)).1

def StreamNP (L : List Bool → Prop) :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (R : Reader Q Γ) (p : ℕ → ℕ),
    Poly p ∧ Fast (verify R) ∧
    (∀ x, L x → ∃ w : List Bool, w.length ≤ p (width x) ∧ verify R (x,w) = true) ∧
    (∀ x w, verify R (x,w) = true → L x)

def tableOf (M : Machine Q Γ) : Reader Q Γ where
  init := M.start
  load := M.input
  pad := M.blank
  rule q a b :=
    let z := M.step q a b
    (z.1,z.2.1,match z.2.2 with
      | .east => some true | .west => some false | .stay => none)
  yes := M.final

def assemble (R : Reader Q Γ) : Machine Q Γ where
  start := R.init
  input := R.load
  blank := R.pad
  step q a b :=
    let z := R.rule q a b
    (z.1,z.2.1,match z.2.2 with
      | some true => .east | some false => .west | none => .stay)
  final := R.yes

theorem assemble_table (M : Machine Q Γ) : assemble (tableOf M) = M := by
  have e : (assemble (tableOf M)).step = M.step := by
    funext q a b
    simp only [assemble,tableOf]
    cases h : (M.step q a b).2.2 <;> simp only [h] <;> rw [← h]
  exact congrArg (fun t => Machine.mk M.start M.input M.blank t M.final) e

theorem verify_eq (R : Reader Q Γ) : verify R = inspectWord (assemble R) := by
  have h : tick R = fun b s => step (assemble R) (s,b) := by
    funext b s
    simp only [tick,step,assemble]
    cases e : (R.rule s.1 (s.2.2.headD R.pad) b).2.2 with
    | none => rfl
    | some u => cases u <;> rfl
  funext z
  rw [verify,h]
  rfl

theorem verify_fast [Fintype Q] [Fintype Γ] (R : Reader Q Γ) : Fast (verify R) := by
  rw [verify_eq];exact inspect_fast _

theorem checked_run (R : Reader Q Γ) (x : List Bool) (b : ℕ → Bool) (t : ℕ) :
    verify R (x,branchWord b t) = (assemble R).final (run (assemble R) x b t).q := by
  rw [verify_eq,← replay_correct]
  rfl

theorem machine_to_stream {L : List Bool → Prop} (h : MachineNP L) : StreamNP L := by
  obtain ⟨Q,Γ,hq,hg,M,p,hp,yes,no⟩ := h
  letI : Fintype Q := hq
  letI : Fintype Γ := hg
  refine ⟨Q,Γ,hq,hg,tableOf M,p,hp,verify_fast _,?_,?_⟩
  · intro x hx
    obtain ⟨b,t,le,ok⟩ := yes x hx
    refine ⟨branchWord b t,?_,?_⟩
    · rw [prefix_length]; exact le.trans (hp.mono (width_len _))
    · rw [checked_run,assemble_table];exact ok
  · intro x w ok
    obtain ⟨b,hb⟩ := prefix_surj w
    rw [←hb,checked_run,assemble_table] at ok
    exact no x b _ ok

theorem stream_to_machine {L : List Bool → Prop} (h : StreamNP L) : MachineNP L := by
  obtain ⟨Q,Γ,hq,hg,R,p,hp,_,yes,no⟩ := h
  refine ⟨Q,Γ,hq,hg,assemble R,_,hp.subst (((Poly.const 2).times .var).plus (.const 1)),?_,?_⟩
  · intro x hx
    obtain ⟨w,hw,ok⟩ := yes x hx
    obtain ⟨b,hb⟩ := prefix_surj w
    rw [width_mask] at hw
    exact ⟨b,w.length,hw,by rw [←checked_run,hb];exact ok⟩
  · intro x b t ok
    exact no x _ ((checked_run R x b t).trans ok)

theorem machine_iff_stream (L : List Bool → Prop) : MachineNP L ↔ StreamNP L :=
  ⟨machine_to_stream,stream_to_machine⟩

theorem stream_verifier {L : List Bool → Prop} (h : StreamNP L) : InNP L := by
  obtain ⟨Q,Γ,_,_,R,p,hp,hv,yes,no⟩ := h
  exact ⟨p,verify R,hp,hv,fun x => ⟨yes x,by rintro ⟨w,_,ok⟩;exact no x w ok⟩⟩

theorem on_codes_iff {A : Type} [Wire A] (L : A → Prop) :
    Boundary.MachineOnCodes L ↔ ∃ N, StreamNP N ∧ ∀ a, L a ↔ N (Wire.encode a) := by
  simp only [Boundary.MachineOnCodes,machine_iff_stream]

theorem hardness_iff_stream {A : Type} [Wire A] (L : A → Prop) :
    MachineHard L ↔ ∀ N : List Bool → Prop, StreamNP N → Reduces N L := by
  simp only [MachineHard,machine_iff_stream]

end Atlas.Discrepancy.BitModel.Replay
