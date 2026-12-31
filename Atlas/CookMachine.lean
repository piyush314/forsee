import Atlas.CookUniform

/-! A one-tape nondeterministic Turing machine with a binary branch
choice per step. A left move at zero leaves the head at zero. Use a
persistent reject state on halted rejecting branches. A machine for a
language must be sound at every time and have a polynomial bound on
accepting witnesses. A clocked total machine satisfies this convention. -/
namespace Atlas.Discrepancy.BitModel.Cook

inductive Motion
  | stay | west | east
deriving DecidableEq, Repr

structure Machine (Q Γ : Type) where
  start : Q
  input : Bool → Γ
  blank : Γ
  step : Q → Γ → Bool → Q × Γ × Motion
  final : Q → Bool

structure Config (Q Γ : Type) where
  q : Q
  pos : ℕ
  tape : ℕ → Γ

variable {Q Γ : Type}

def inputAt (M : Machine Q Γ) (x : List Bool) (i : ℕ) :=
  if i+1 ≤ x.length then M.input (x[i]?.getD false) else M.blank

def shiftHead : Motion → ℕ → ℕ
  | .stay,i => i
  | .west,i => i-1
  | .east,i => i+1

def advanceTape (M : Machine Q Γ) (c : Config Q Γ) (b : Bool) : Config Q Γ :=
  let (q,a,d) := M.step c.q (c.tape c.pos) b
  ⟨q,shiftHead d c.pos,fun i => if i = c.pos then a else c.tape i⟩

def run (M : Machine Q Γ) (x : List Bool) (b : ℕ → Bool) : ℕ → Config Q Γ
  | 0 => ⟨M.start,0,inputAt M x⟩
  | t+1 => advanceTape M (run M x b t) (b t)

theorem head_bound (M : Machine Q Γ) (x : List Bool) (b : ℕ → Bool) (t : ℕ) :
    (run M x b t).pos ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [run]
    simp only [advanceTape]
    cases (M.step (run M x b t).q ((run M x b t).tape (run M x b t).pos) (b t)).2.2 <;>
      simp only [shiftHead] <;> omega

def Decides (M : Machine Q Γ) (p : ℕ → ℕ) (L : List Bool → Prop) :=
  (∀ x, L x → ∃ b t, t ≤ p x.length ∧ M.final (run M x b t).q = true) ∧
  (∀ x b t, M.final (run M x b t).q = true → L x)

def MachineNP (L : List Bool → Prop) :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (M : Machine Q Γ) (p : ℕ → ℕ),
    Poly p ∧ Decides M p L

abbrev SymbolAt (Q Γ : Type) := Γ × Option Q × Bool

def mark (c : Config Q Γ) (i : ℕ) (s : Bool) : SymbolAt Q Γ :=
  (c.tape i, if i = c.pos then some c.q else none, s)

def send (M : Machine Q Γ) (b : Bool) (a : SymbolAt Q Γ) (ok : Motion → Bool) : Option Q :=
  a.2.1.bind fun q =>
    let h := M.step q a.1 b
    if ok h.2.2 then some h.1 else none

def nextQ (M : Machine Q Γ) (z b : Bool) (l a r : SymbolAt Q Γ) :=
  (send M b a (fun d => decide (d = .stay) || (z && decide (d = .west)))).or
    ((send M b l (fun d => (!z) && decide (d = .east))).or
      (send M b r (fun d => decide (d = .west))))

def writeCell (M : Machine Q Γ) (b : Bool) (a : SymbolAt Q Γ) :=
  match a.2.1 with
  | none => a.1
  | some q => (M.step q a.1 b).2.1

def signal (M : Machine Q Γ) (a r : SymbolAt Q Γ) :=
  a.2.2 || r.2.2 || a.2.1.any M.final

def simulate (M : Machine Q Γ) : Local (SymbolAt Q Γ) where
  start z active bit := (if active then M.input bit else M.blank,
    if z then some M.start else none,false)
  update z b l a r := (writeCell M b a,nextQ M z b l a r,signal M a r)
  read a := a.2.2

theorem write_ok (M : Machine Q Γ) (b : Bool) (c : Config Q Γ) (i : ℕ) (s : Bool) :
    writeCell M b (mark c i s) = (advanceTape M c b).tape i := by
  by_cases h : i = c.pos <;> simp [writeCell,mark,h,advanceTape]

theorem send_ok (M : Machine Q Γ) (b : Bool) (c : Config Q Γ) (i : ℕ) (s : Bool)
    (ok : Motion → Bool) :
    send M b (mark c i s) ok =
      if i = c.pos ∧ ok (M.step c.q (c.tape c.pos) b).2.2 then
        some (M.step c.q (c.tape c.pos) b).1 else none := by
  by_cases h : i = c.pos <;> simp [send,mark,h]

theorem next_ok (M : Machine Q Γ) (b : Bool) (c : Config Q Γ) (i : ℕ) (u v w : Bool) :
    nextQ M (decide (i = 0)) b (mark c (i-1) u) (mark c i v) (mark c (i+1) w) =
    if i = (advanceTape M c b).pos then some (advanceTape M c b).q else none := by
  simp only [nextQ,send_ok,advanceTape]
  cases h : (M.step c.q (c.tape c.pos) b).2.2 <;> simp [shiftHead,Option.or] <;>
    split_ifs <;> first | rfl | omega

def pulses (M : Machine Q Γ) (x : List Bool) (b : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,_ => false
  | t+1,i => pulses M x b t i || pulses M x b t (i+1) ||
    (decide (i = (run M x b t).pos) && M.final (run M x b t).q)

theorem simulated (M : Machine Q Γ) (x : List Bool) (b : ℕ → Bool) (t i : ℕ) :
    history (simulate M) x b t i = mark (run M x b t) i (pulses M x b t i) := by
  induction t generalizing i with
  | zero => simp [history,initialRow,simulate,mark,run,inputAt,pulses]
  | succ t ih =>
    simp only [history,ih]
    simp only [simulate,write_ok,next_ok,run,pulses]
    simp only [signal,mark]
    by_cases h : i = (run M x b t).pos <;> simp [h]

theorem pulse_sound (M : Machine Q Γ) (x : List Bool) (b : ℕ → Bool) (t i : ℕ)
    (h : pulses M x b t i = true) : ∃ s, M.final (run M x b s).q = true := by
  induction t generalizing i with
  | zero => contradiction
  | succ t ih =>
    rw [pulses,Bool.or_eq_true,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with (h|h)|h
    · exact ih _ h
    · exact ih _ h
    · exact ⟨t,h.2⟩

theorem pulse_left (M : Machine Q Γ) (x : List Bool) (b : ℕ → Bool) (t i : ℕ)
    (h : pulses M x b t i = true) : pulses M x b (t+i) 0 = true := by
  induction i generalizing t with
  | zero => exact h
  | succ i ih =>
    rw [show t+(i+1) = t+1+i by omega]
    exact ih _ (by simp [pulses,h])

theorem pulse_persists (M : Machine Q Γ) (x : List Bool) (b : ℕ → Bool) (t u : ℕ)
    (h : pulses M x b t 0 = true) (he : t ≤ u) : pulses M x b u 0 = true := by
  induction he with
  | refl => exact h
  | step _ ih => simp [pulses,ih]

theorem machine_local {L : List Bool → Prop} (h : MachineNP L) : LocalNP L := by
  obtain ⟨Q,Γ,hq,hg,M,p,hp,yes,no⟩ := h
  letI : Fintype Q := hq
  letI : Fintype Γ := hg
  refine ⟨_,alphabet _,simulate M,_,(hp.plus hp).plus (.const 1),fun x => ?_⟩
  simp only [accepts,simulated]
  simp only [simulate,mark]
  constructor
  · intro hx
    obtain ⟨b,t,ht,hb⟩ := yes x hx
    have h := head_bound M x b t
    have he : pulses M x b (t+1) (run M x b t).pos = true := by simp [pulses,hb]
    exact ⟨b,pulse_persists _ _ _ _ _ (pulse_left _ _ _ _ _ he) (by omega)⟩
  · rintro ⟨b,h⟩
    obtain ⟨s,hs⟩ := pulse_sound M x b _ _ h
    exact no x b s hs

theorem cook_levin {L : List Bool → Prop} (h : MachineNP L) : Reduces L threeSAT :=
  local_reduction (machine_local h)

end Atlas.Discrepancy.BitModel.Cook
