import Atlas.VerifierEquivalence

/-! On data with an effective encoder, an explicit normal form bridges
typed verification and machines running on valid codes. The witness bound
is uniform even on off-domain words, while the external language need only
agree on the valid words. No decoder is postulated. -/
namespace Atlas.Discrepancy.BitModel.Replay
open Cook Boundary
variable {A B : Type} [Wire A] [Wire B]

def EncodableFast (A : Type) [Wire A] := Fast (fun x : A => Wire.encode x)

theorem enc_bool : EncodableFast Bool := by
  change Fast (fun x : Bool => [x])
  exact .prim .single

theorem enc_pair (ha : EncodableFast A) (hb : EncodableFast B) : EncodableFast (A × B) := by
  have i : Fast (fun x : A × B => x) := .prim .copy
  exact (i.out₁.thenDo ha).listJoin (i.out₂.thenDo hb)

theorem enc_list (ha : EncodableFast A) : EncodableFast (List A) := by
  have e : (fun x : List A => Wire.encode x) =
      (fun x => (x.map (fun a => true :: Wire.encode a)).flatten ++ [false]) := by
    funext x
    change listCode x = _
    induction x with
    | nil => rfl
    | cons a xs ih => simp [listCode,ih]
  unfold EncodableFast
  rw [e]
  exact ((fast_cons (.fixed true) ha).mapList.thenDo (.prim .flatten)).listJoin (.fixed _)

theorem enc_string : EncodableFast (List Bool) := enc_list enc_bool

def Shortenable {Q Γ : Type} (R : Reader Q Γ) (p : ℕ → ℕ) :=
  ∀ y w, verify R (y,w) = true →
    ∃ u : List Bool, u.length ≤ p y.length ∧ verify R (y,u) = true

def wireCheck {Q Γ : Type} (R : Reader Q Γ) (z : A × List Bool) :=
  verify R (Wire.encode z.1,z.2)

def WireVerifier (L : A → Prop) :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (R : Reader Q Γ) (p : ℕ → ℕ),
    Poly p ∧ Shortenable R p ∧ Fast (wireCheck (A := A) R) ∧
      ∀ x, L x ↔ ∃ b : List Bool, b.length ≤ p (width x) ∧ wireCheck R (x,b) = true

theorem typed_membership {L : A → Prop} (h : WireVerifier L) : InNP L := by
  obtain ⟨_,_,_,_,R,p,hp,_,hf,e⟩ := h
  exact ⟨p,wireCheck R,hp,hf,e⟩

theorem extract_verifier {L : A → Prop} (ha : EncodableFast A)
    (h : MachineOnCodes L) : WireVerifier L := by
  obtain ⟨N,hn,e⟩ := h
  obtain ⟨Q,Γ,hQ,hΓ,R,p,hp,hv,yes,no⟩ := machine_to_stream hn
  have i : Fast (fun x : A × List Bool => x) := .prim .copy
  refine ⟨Q,Γ,hQ,hΓ,R,_,hp.subst (((Poly.const 2).times .var).plus (.const 1)),?_,
    ((i.out₁.thenDo ha).zipOut i.out₂).thenDo hv,?_⟩
  · intro y w hw
    simpa only [width_mask] using yes y (no y w hw)
  intro x
  rw [e]
  constructor
  · intro h
    obtain ⟨b,le,g⟩ := yes _ h
    rw [width_mask] at le
    exact ⟨b,le,g⟩
  rintro ⟨b,_,g⟩
  exact no _ b g

theorem compile_verifier {L : A → Prop} (h : WireVerifier L) : MachineOnCodes L := by
  obtain ⟨Q,Γ,hQ,hΓ,R,p,hp,hs,_,e⟩ := h
  let N := fun y : List Bool => ∃ w, verify R (y,w) = true
  have hn : StreamNP N := by
    letI : Fintype Q := hQ
    letI : Fintype Γ := hΓ
    refine ⟨Q,Γ,hQ,hΓ,R,p,hp,verify_fast _,?_,fun _ w hw => ⟨w,hw⟩⟩
    rintro x ⟨w,hw⟩
    obtain ⟨u,le,g⟩ := hs x w hw
    exact ⟨u,le.trans (hp.mono (width_len x)),g⟩
  refine ⟨N,stream_to_machine hn,fun x => ?_⟩
  rw [e]
  constructor
  · rintro ⟨b,_,hb⟩
    exact ⟨b,hb⟩
  rintro ⟨b,hb⟩
  exact hs _ b hb

theorem wire_iff (ha : EncodableFast A) (L : A → Prop) :
    MachineOnCodes L ↔ WireVerifier L := ⟨extract_verifier ha,compile_verifier⟩

theorem strict_typed_extension : InNP suffixEmpty ∧ ¬ WireVerifier suffixEmpty :=
  ⟨suffix_np,fun h => no_machine_on_valid_codes (compile_verifier h)⟩

end Atlas.Discrepancy.BitModel.Replay
