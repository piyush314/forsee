import Atlas.ExecPolynomial
import Atlas.ExecBoxCounter

/-! The final statements need only data and a positive tolerance. Input
size counts dimensions, sign bits and binary numerator/denominator payloads.
The precision exponent is derived from the denominator of the tolerance. -/
namespace Atlas.Discrepancy.Execution
open Ellipsoid BitCost Finset

def payload (x : ℚ) := x.num.natAbs.size + x.den.size + 1

theorem payload_bound (x : ℚ) : sized (payload x) x := by
  constructor <;> apply le_of_lt <;> apply Nat.size_le.mp <;> unfold payload <;> omega

theorem reciprocal_bound {x : ℚ} {s : ℕ} (h : sized s x) : 1/x ≤ 2^s := by
  rw [one_div]
  exact (le_abs_self _).trans (size_abs s _ (size_inv h))

variable {I P : Type} [Fintype I] [Fintype P]
def dataSize (D : Data I P) :=
  Fintype.card I + Fintype.card P + (∑ i, ∑ j, payload (D.rows i j)) + ∑ j, payload (D.bias j)

def sizeThree (D : Data I P) (η : ℚ) := dataSize D + payload η
def sizeHeavy (D : Data I P) (ε η : ℚ) := sizeThree D η + payload ε

theorem data_size_spec (D : Data I P) (s : ℕ) (h : dataSize D ≤ s) :
    Fintype.card I ≤ s ∧ Fintype.card P ≤ s ∧ encoded s D := by
  unfold dataSize at h
  refine ⟨by omega,by omega,?_,?_⟩
  · intro i j
    have a : payload (D.rows i j) ≤ ∑ j, payload (D.rows i j) :=
      single_le_sum (f := fun j => payload (D.rows i j)) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have b : (∑ j, payload (D.rows i j)) ≤ ∑ i, ∑ j, payload (D.rows i j) :=
      single_le_sum (f := fun i => ∑ j, payload (D.rows i j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact sized_mono (by omega) (payload_bound _)
  · intro j
    have a : payload (D.bias j) ≤ ∑ j, payload (D.bias j) :=
      single_le_sum (f := fun j => payload (D.bias j)) (fun _ _ => Nat.zero_le _) (mem_univ j)
    exact sized_mono (by omega) (payload_bound _)

variable [LinearOrder I] [LinearOrder P]

theorem run_three_gates (D : Data I P) (η : ℚ) (he : 0 < η) :
    let z := runThree D η
    z.1 = algorithmThree D η ∧
    (z.2.map drive).map Net.out = z.2.map reference ∧
    ((z.2.map drive).map Net.gates).sum = work z.2 ∧
    work z.2 ≤ threePolynomial (sizeThree D η) := by
  let s := sizeThree D η
  obtain ⟨hn,hp,hd⟩ := data_size_spec D s (Nat.le_add_right _ _)
  have ha := sized_mono (show payload η ≤ s from Nat.le_add_left _ _) (payload_bound η)
  obtain ⟨e,h⟩ := three_execution D η s s s hd ha he (reciprocal_bound ha)
  exact ⟨e,h.values,congrArg List.sum h.gates,h.bound.trans (three_poly.bound hn hp)⟩

theorem run_heavy_gates (D : Data I P) (ε η : ℚ) (he : 0 < η) :
    let z := runHeavy D ε η
    z.1 = heavySolve D ε η ∧ z.1.2 = 2^(heavyQ D ε).card ∧
    (z.2.map drive).map Net.out = z.2.map reference ∧
    ((z.2.map drive).map Net.gates).sum = work z.2 ∧
    work z.2 ≤ z.1.2 * heavyPolynomial (sizeHeavy D ε η) := by
  let s := sizeHeavy D ε η
  obtain ⟨hn,hp,hd⟩ := data_size_spec D s (by dsimp [s,sizeHeavy,sizeThree];omega)
  have ha := sized_mono (show payload η ≤ s by dsimp [s,sizeHeavy,sizeThree];omega)
    (payload_bound η)
  have hf := sized_mono (show payload ε ≤ s from Nat.le_add_left _ _) (payload_bound ε)
  obtain ⟨e,h⟩ := heavy_execution D ε η s s s hd ha hf he (reciprocal_bound ha)
  have hl : (runHeavy D ε η).1.2 = 2^(heavyQ D ε).card := by
    simp only [runHeavy,init_value,leaf_count,length_sort]
  refine ⟨e,hl,h.values,congrArg List.sum h.gates,h.bound.trans ?_⟩
  dsimp only
  rw [hl,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (heavy_poly.bound hn hp)

theorem three_guarantee (D : Data I P) (η : ℚ) (he : 0 < η)
    (R : ℝ) (hc : ∀ i, energy (rowsR D i) ≤ R^2) :
    let z := runThree D η
    Binary (liftV z.1) ∧
    (∀ w, Binary w → objective D (liftV z.1) ≤ objective D w + ((rowsR D).rank:ℝ)*R^2/4+η) ∧
    work z.2 ≤ threePolynomial (sizeThree D η) := by
  obtain ⟨e,_,_,hc'⟩ := run_three_gates D η he
  obtain ⟨u,v⟩ := algorithmThree_spec D η he R hc
  dsimp only
  rw [e]
  exact ⟨u,v,hc'⟩

theorem heavy_guarantee (D : Data I P) (ε η : ℚ) (he : 0 < η) (hf : 0 < ε)
    (hr : 0 < ((rowsR D).rank:ℝ)) (hv : 0 < total (rowsR D)) :
    let z := runHeavy D ε η
    Binary (liftV z.1.1) ∧
    (∀ w, Binary w → objective D (liftV z.1.1) ≤
      objective D w + ε*(total (rowsR D)/12) + η) ∧
    work z.2 ≤ 2^⌈3*((rowsR D).rank:ℝ)/ε⌉₊ * heavyPolynomial (sizeHeavy D ε η) := by
  obtain ⟨e,_,_,_,hu⟩ := run_heavy_gates D ε η he
  obtain ⟨le,u,v⟩ := heavySolve_spec D ε η hf he hr hv
  dsimp only
  rw [e] at hu ⊢
  exact ⟨u,v,hu.trans (Nat.mul_le_mul_right _ le)⟩

end Atlas.Discrepancy.Execution
