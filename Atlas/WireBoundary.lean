import Atlas.WireDiagonal

/-! Separation even when a recognizer is required to work only on valid codes.
The first field ends either just after a natural or two bits later. The last
field is an ordinary list of bits. Typed projection is a primitive. -/
namespace Atlas.Discrepancy.BitModel.Boundary
open Cook

structure Key where
  val : ℕ

noncomputable def delimiter (n : ℕ) : List Bool := by
  classical
  exact if contrary n then [true,false] else []

noncomputable instance keyCode : Wire Key where
  encode k := Wire.encode k.val ++ delimiter k.val
  separate := by
    rintro ⟨n⟩ ⟨m⟩ u v h
    simp only [List.append_assoc] at h
    obtain ⟨rfl,e⟩ := Wire.separate h
    exact ⟨rfl,List.append_cancel_left e⟩

theorem key_overhead (k : Key) : width k ≤ width k.val + 2 := by
  change (Wire.encode k.val ++ delimiter k.val).length ≤ (Wire.encode k.val).length + 2
  rw [List.length_append]
  unfold delimiter
  split <;> simp

abbrev Input := Key × List Bool
def readEmpty (x : Input) := decide (x.2.length = 0)
def suffixEmpty (x : Input) := readEmpty x = true

theorem suffix_fast : Fast readEmpty :=
  (Fast.prim (Basic.snd (A := Key) (B := List Bool))).length.same (.fixed 0)

theorem suffix_easy : DecidesInP suffixEmpty := ⟨_,suffix_fast,fun _ => Iff.rfl⟩

theorem suffix_np : InNP suffixEmpty := by
  refine ⟨_,_,Poly.const 0,(Fast.prim .fst).thenDo suffix_fast,fun x => ?_⟩
  exact ⟨fun h => ⟨[],le_rfl,h⟩,by rintro ⟨_,_,h⟩;exact h⟩

noncomputable def sample (n : ℕ) : Input := by
  classical
  exact (⟨n⟩, if contrary n then [] else [false])

theorem valid_probe (n : ℕ) :
    Wire.encode (sample n) = probe n ∧ (suffixEmpty (sample n) ↔ contrary n) := by
  classical
  change ((Wire.encode n ++ delimiter n) ++ Wire.encode (sample n).2 = probe n) ∧ _
  by_cases h : contrary n
  · simp only [sample,delimiter,if_pos h,List.append_assoc,probe]
    exact ⟨rfl,iff_of_true rfl h⟩
  · simp only [sample,delimiter,if_neg h,List.append_assoc,probe]
    exact ⟨rfl,iff_of_false (by simp [suffixEmpty,readEmpty]) h⟩

def MachineOnCodes {A : Type} [Wire A] (L : A → Prop) :=
  ∃ N, MachineNP N ∧ ∀ a, L a ↔ N (Wire.encode a)

theorem no_machine_on_valid_codes : ¬ MachineOnCodes suffixEmpty := by
  rintro ⟨N,hn,he⟩
  obtain ⟨c,hc⟩ := machine_code hn
  apply no_recognizer c
  intro n
  rw [← (valid_probe n).2,he,(valid_probe n).1,hc]

theorem unrestricted_equivalence_false :
    ¬ (∀ (A : Type) [Wire A] (L : A → Prop), InNP L ↔ MachineOnCodes L) :=
  fun h => no_machine_on_valid_codes ((h Input suffixEmpty).mp suffix_np)

theorem no_general_compiler :
    ¬ (∀ (A : Type) [Wire A] (L : A → Prop), DecidesInP L → MachineOnCodes L) :=
  fun h => no_machine_on_valid_codes (h Input suffixEmpty suffix_easy)

theorem hard_implies_machine {A : Type} [Wire A] {L : A → Prop} (h : Hard L) :
    MachineHard L := fun M hm => h M (machine_verifier hm)

theorem pull_machine {A : Type} [Wire A] {L : A → Prop}
    (hp : Fast (fun a : A => Wire.encode a)) (h : MachineOnCodes L) : InNP L := by
  obtain ⟨N,hn,he⟩ := h
  have hw : Fast (fun y : List Bool => width y) := by
    have hi : Fast (fun x : List Bool => x) := .prim .copy
    simp_rw [width_mask]
    exact ((Fast.fixed 2).mul hi.length).add (.fixed 1)
  exact (machine_verifier hn).pullback ⟨_,hp,he⟩ hw

end Atlas.Discrepancy.BitModel.Boundary
