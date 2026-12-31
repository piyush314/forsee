import Atlas.WireBoundary

/-! Deterministic replay on a finite certificate. The left stack is reversed.
The right stack starts at the current cell. Its implicit tail is all blank.
Certificates are consumed from right to left, as in Runs.scan. -/
namespace Atlas.Discrepancy.BitModel.Replay
open Cook
variable {Q Γ : Type}

abbrev Snapshot (Q Γ : Type) := Q × List Γ × List Γ

def boot (M : Machine Q Γ) (x : List Bool) : Snapshot Q Γ :=
  (M.start,[],x.map M.input)

def decode (M : Machine Q Γ) (s : Snapshot Q Γ) : Config Q Γ :=
  ⟨s.1,s.2.1.length, fun i => (s.2.1.reverse ++ s.2.2)[i]?.getD M.blank⟩

def move (M : Machine Q Γ) (l r : List Γ) (a : Γ) (d : Motion) : List Γ × List Γ :=
  match d with
  | .east => (a::l,r.tail)
  | .west => if l.length = 0 then (l,a::r.tail)
      else (l.tail,l.headD M.blank::a::r.tail)
  | .stay => (l,a::r.tail)

def step (M : Machine Q Γ) (s : Snapshot Q Γ × Bool) : Snapshot Q Γ :=
  let z := M.step s.1.1 (s.1.2.2.headD M.blank) s.2
  (z.1, move M s.1.2.1 s.1.2.2 z.2.1 z.2.2)

theorem boot_decode (M : Machine Q Γ) (x : List Bool) :
    decode M (boot M x) = run M x (fun _ => false) 0 := by
  simp only [decode,boot,run,List.reverse_nil,List.nil_append,List.length_nil]
  congr 1
  funext i
  unfold inputAt
  by_cases h : i < x.length
  · simp [show i+1 ≤ x.length from h,h,List.getElem?_eq_getElem]
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt h), show ¬ i+1 ≤ x.length from h]

theorem head_decode (M : Machine Q Γ) (s : Snapshot Q Γ) :
    (decode M s).tape (decode M s).pos = s.2.2.headD M.blank := by
  simp only [decode]
  rw [List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self]
  cases s.2.2 <;> rfl

theorem move_decode (M : Machine Q Γ) (l r : List Γ) (a : Γ) (d : Motion) :
    (move M l r a d).1.length = shiftHead d l.length ∧
    (move M l r a d).1.reverse ++ (move M l r a d).2 = l.reverse ++ a :: r.tail := by
  cases d <;> cases l <;> simp [move,shiftHead,List.append_assoc]

theorem write_decode (l r : List Γ) (a b : Γ) (i : ℕ) :
    (l.reverse ++ a :: r.tail)[i]?.getD b =
    if i = l.length then a else (l.reverse ++ r)[i]?.getD b := by
  by_cases h : i < l.length
  · have k : i < l.reverse.length := by simpa
    rw [if_neg (ne_of_lt h),List.getElem?_append_left k,List.getElem?_append_left k]
  have k : l.reverse.length ≤ i := by simpa using Nat.le_of_not_lt h
  rw [List.getElem?_append_right k,List.getElem?_append_right k,List.length_reverse]
  split
  · next e => rw [e,Nat.sub_self];rfl
  · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show i-l.length ≠ 0 by omega)
    rw [hj]
    cases r <;> simp

theorem step_decode (M : Machine Q Γ) (s : Snapshot Q Γ) (b : Bool) :
    decode M (step M (s,b)) = advanceTape M (decode M s) b := by
  let z := M.step s.1 (s.2.2.headD M.blank) b
  have e := move_decode M s.2.1 s.2.2 z.2.1 z.2.2
  simp only [advanceTape,head_decode]
  simp only [decode,step]
  rw [e.1,e.2]
  congr 1
  funext i
  exact write_decode _ _ _ _ _

def replay (M : Machine Q Γ) (x b : List Bool) :=
  b.foldr (fun u s => step M (s,u)) (boot M x)

def inspectWord (M : Machine Q Γ) (z : List Bool × List Bool) :=
  M.final (replay M z.1 z.2).1

def branchWord (b : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | t+1 => b t :: branchWord b t

@[simp] theorem prefix_length (b : ℕ → Bool) (t : ℕ) : (branchWord b t).length = t := by
  induction t <;> simp_all [branchWord]

theorem prefix_surj (w : List Bool) : ∃ b, branchWord b w.length = w := by
  have aux : ∀ t, ∀ u v : ℕ → Bool, (∀ i < t, u i = v i) → branchWord u t = branchWord v t := by
    intro t
    induction t with
    | zero => intros;rfl
    | succ t ih =>
      intro u v h
      rw [branchWord,branchWord,h t (by omega),ih u v (fun i hi => h i (by omega))]
  induction w with
  | nil => exact ⟨fun _ => false,rfl⟩
  | cons a w ih =>
    obtain ⟨b,e⟩ := ih
    refine ⟨Function.update b w.length a,?_⟩
    rw [List.length_cons,branchWord,Function.update_self,aux _ _ b
      (fun i hi => Function.update_of_ne (ne_of_lt hi) _ _),e]

theorem replay_correct (M : Machine Q Γ) (x : List Bool) (b : ℕ → Bool) (t : ℕ) :
    decode M (replay M x (branchWord b t)) = run M x b t := by
  induction t with
  | zero => exact boot_decode M x
  | succ t ih =>
    change decode M (step M (replay M x (branchWord b t), b t)) = _
    rw [step_decode,ih,run]

end Atlas.Discrepancy.BitModel.Replay
