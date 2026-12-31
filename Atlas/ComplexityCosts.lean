import Atlas.Complexity

/-! End-to-end bit bounds. In particular the clock for allowed certificates
is a polynomial in the instance width alone. -/
namespace Atlas.Discrepancy.BitModel
variable {A B : Type} [Wire A] [Wire B]

theorem Reduces.clock {L : A → Prop} {M : B → Prop} (h : Reduces L M) :
    ∃ f : A → B, ∃ t p, Runs f t ∧ Poly p ∧
      ∀ x, (L x ↔ M (f x)) ∧ t x + width (f x) ≤ p (width x) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨t,p,ht,hp,hb⟩ := hf.bit_bound
  exact ⟨f,t,p,ht,hp,fun x => ⟨he x,hb x⟩⟩

theorem InNP.clock {L : A → Prop} (h : InNP L) :
    ∃ v : A × List Bool → Bool, ∃ t p q, Runs v t ∧ Poly p ∧ Poly q ∧
      (∀ x, L x ↔ ∃ b, List.length b ≤ p (width x) ∧ v (x,b) = true) ∧
      ∀ x b, List.length b ≤ p (width x) → t (x,b) + width b ≤ q (width x) := by
  obtain ⟨p,v,hp,hv,he⟩ := h
  obtain ⟨t,q,ht,hq,hb⟩ := hv.bit_bound
  have hlen := ((Poly.const 2).times hp).plus (.const 1)
  refine ⟨v,t,p,_,ht,hp,(hq.subst (Poly.var.plus hlen)).plus hlen,he,?_⟩
  intro x b hl
  have h₁ : width b ≤ 2*p (width x) + 1 := by rw [width_mask];omega
  have h₂ : width (x,b) ≤ width x + (2*p (width x) + 1) := by rw [width_pair];omega
  exact Nat.add_le_add (le_trans (Nat.le_add_right _ _) ((hb _).trans (hq.mono h₂))) h₁

def unaryCode (xs : List ℕ) := xs.map (fun n => List.replicate n false)

theorem unary_width (xs : List ℕ) :
    width (unaryCode xs) = 2 * (xs.length + xs.sum) + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change width (List.replicate x false :: unaryCode xs) = _
    rw [width_cons,ih,width_mask,List.length_replicate,List.length_cons,List.sum_cons]
    omega

theorem Pseudo.clock {L : List ℕ → Prop} (h : Pseudo L) :
    ∃ v : List (List Bool) → Bool, ∃ t p, Runs v t ∧ Poly p ∧
      ∀ xs, (v (unaryCode xs) = true ↔ L xs) ∧ t (unaryCode xs) ≤ p (xs.length + xs.sum) := by
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨t,q,ht,hq,hb⟩ := hv.bit_bound
  refine ⟨v,t,_,ht,hq.subst (((Poly.const 2).times .var).plus (.const 1)),fun xs => ⟨?_,?_⟩⟩
  · simpa [unaryCode,Function.comp_def] using he (unaryCode xs)
  · have hw := hb (unaryCode xs)
    rw [unary_width] at hw
    exact le_trans (Nat.le_add_right _ _) hw

def DecidesInP (L : A → Prop) :=
  ∃ v : A → Bool, Fast v ∧ ∀ x, L x ↔ v x = true

theorem DecidesInP.pullback {L : A → Prop} {M : B → Prop} (h : DecidesInP M)
    (r : Reduces L M) : DecidesInP L := by
  obtain ⟨f,hf,e⟩ := r
  obtain ⟨v,hv,q⟩ := h
  exact ⟨_,hf.thenDo hv,fun x => (e x).trans (q _)⟩

theorem Hard.collapse {L : A → Prop} (h : Hard L) (k : DecidesInP L)
    (M : B → Prop) (hm : InNP M) : DecidesInP M := k.pullback (h M hm)

end Atlas.Discrepancy.BitModel
