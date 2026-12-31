import Atlas.ReplayTape

/-! Polynomial typed execution of the replay verifier. A transition is a finite
lookup plus stack operations. In particular there is no primitive oracle for a
tape step. Each move adds only a bounded amount of code to the stacks. -/
namespace Atlas.Discrepancy.BitModel.Replay
open Cook

noncomputable def finiteWire (A : Type) [Fintype A] : Wire A where
  encode a := Wire.encode (Fintype.equivFin A a).val
  separate := by
    intro x y u v h
    obtain ⟨e,e'⟩ := Wire.separate h
    exact ⟨(Fintype.equivFin A).injective (Fin.ext e),e'⟩

variable {A B C : Type} [Wire A] [Wire B] [Wire C]

theorem finite_lookup [Fintype B] [Nonempty C] {f : A → B} (hf : Fast f)
    (g : A → B → C) (hg : ∀ b, Fast (fun a => g a b)) :
    Fast (fun a => g a (f a)) := by
  classical
  have aux (l : List B) :
      ∃ k : A → C, Fast k ∧ ∀ a, f a ∈ l → k a = g a (f a) := by
    induction l with
    | nil => exact ⟨_,.fixed (Classical.arbitrary C),by simp⟩
    | cons b l ih =>
      obtain ⟨k,hk,e⟩ := ih
      refine ⟨_,(hf.same (.fixed b)).branchOn (hg b) hk,?_⟩
      intro a ha
      by_cases h : f a = b
      · simp [h]
      · have := e a ((List.mem_cons.mp ha).resolve_left h)
        simp [h,this]
  obtain ⟨k,hk,e⟩ := aux Finset.univ.toList
  rwa [← show k = (fun a => g a (f a)) from funext fun a => e a (by simp)]

theorem finite_fast [Fintype A] [Nonempty B] (g : A → B) : Fast g :=
  finite_lookup (f := id) (.prim .copy) (fun _ a => g a) (fun _ => .fixed _)

variable {Q Γ : Type} [Wire Q] [Wire Γ]

omit [Wire Q] in
theorem move_fast (M : Machine Q Γ) {l r : A → List Γ} (hl : Fast l) (hr : Fast r)
    (a : Γ) (d : Motion) : Fast (fun x => move M (l x) (r x) a d) := by
  have rt : Fast (fun x => (r x).tail) := hr.thenDo (.prim .pop)
  have rh : Fast (fun x => (l x).headD M.blank) :=
    (hl.zipOut (.fixed M.blank)).thenDo (.prim .read)
  have tail := fast_cons (.fixed a) rt
  cases d with
  | east => exact (fast_cons (.fixed a) hl).zipOut rt
  | stay => exact hl.zipOut tail
  | west =>
    convert (hl.length.same (.fixed 0)).branchOn (hl.zipOut tail)
      ((hl.thenDo (.prim .pop)).zipOut (fast_cons rh tail)) using 1
    funext x
    simp only [move,decide_eq_true_eq]

theorem step_fast [Fintype Q] [Fintype Γ] (M : Machine Q Γ) : Fast (step M) := by
  letI : Nonempty (Snapshot Q Γ) := ⟨(M.start,[],[])⟩
  have h : Fast (fun z : Snapshot Q Γ × Bool => z) := .prim .copy
  let f := fun z : Snapshot Q Γ × Bool =>
    (z.1.1,z.1.2.2.headD M.blank,z.2)
  have hf : Fast f := h.out₁.out₁.zipOut
    (((h.out₁.out₂.out₂.zipOut (.fixed M.blank)).thenDo (.prim .read)).zipOut h.out₂)
  exact finite_lookup hf (fun z y =>
    let r := M.step y.1 y.2.1 y.2.2
    (r.1,move M z.1.2.1 z.1.2.2 r.2.1 r.2.2))
    (fun _ => (Fast.fixed _).zipOut (move_fast M h.out₁.out₂.out₁ h.out₁.out₂.out₂ _ _))

def maxWord (A : Type) [Fintype A] [Wire A] := Finset.univ.sup (fun a : A => width a)

theorem width_cap [Fintype A] (a : A) : width a ≤ maxWord A :=
  Finset.le_sup (f := fun x : A => width x) (Finset.mem_univ _)

omit [Wire Q] in
theorem stack_bound [Fintype Γ] (M : Machine Q Γ) (l r : List Γ) (a : Γ) (d : Motion) :
    width (move M l r a d) ≤ width (l,r) + 2*(maxWord Γ+1) := by
  have t : width r.tail ≤ width r := width_subsequence (List.tail_sublist _)
  have b := width_cap a
  have e := width_cap (l.headD M.blank)
  have v : width l.tail ≤ width l := width_subsequence (List.tail_sublist _)
  cases d <;> simp only [move] <;> (try split_ifs) <;> simp only [width_pair,width_cons] <;> omega

def increment (Q Γ : Type) [Wire Q] [Wire Γ] [Fintype Q] [Fintype Γ] :=
  maxWord Q + 2*(maxWord Γ+1)

theorem step_width [Fintype Q] [Fintype Γ] (M : Machine Q Γ)
    (s : Snapshot Q Γ) (b : Bool) :
    width (step M (s,b)) ≤ width s + increment Q Γ := by
  obtain ⟨q,l,r⟩ := s
  let z := M.step q (r.headD M.blank) b
  change width (z.1,move M l r z.2.1 z.2.2) ≤ width (q,l,r) + _
  rw [width_pair,width_pair q,increment]
  have := stack_bound M l r z.2.1 z.2.2
  have := width_cap z.1
  omega

theorem trace_width [Fintype Q] [Fintype Γ] (M : Machine Q Γ)
    (s : Snapshot Q Γ) (l : List Bool) :
    width (l.foldr (fun b t => step M (t,b)) s) ≤
      width s + increment Q Γ * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons,List.length_cons,Nat.mul_succ,← Nat.add_assoc]
    exact (step_width M _ _).trans (Nat.add_le_add_right ih _)

omit [Wire Q] [Wire Γ] in
theorem inspect_fast [Fintype Q] [Fintype Γ] (M : Machine Q Γ) : Fast (inspectWord M) := by
  letI := finiteWire Q
  letI := finiteWire Γ
  letI : Nonempty Γ := ⟨M.blank⟩
  have h : Fast (fun z : List Bool × List Bool => z) := .prim .copy
  have hb : Fast (boot M) := (Fast.fixed M.start).zipOut
    ((Fast.fixed []).zipOut (finite_fast M.input).mapList)
  have hs := (step_fast M).scanList
      (Poly.var.plus ((Poly.const (increment Q Γ)).times .var)) (by
    intro s l
    refine (trace_width M s l).trans (Nat.add_le_add ?_ (Nat.mul_le_mul_left _ ?_))
    · rw [width_pair s l];exact Nat.le_add_right _ _
    · rw [width_pair];exact (width_len l).trans (Nat.le_add_left _ _))
  exact ((((h.out₁.thenDo hb).zipOut h.out₂).thenDo hs).out₁).thenDo (finite_fast M.final)

end Atlas.Discrepancy.BitModel.Replay
