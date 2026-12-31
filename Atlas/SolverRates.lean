import Atlas.SolverBudget
import Atlas.Complexity

/-! Resource consequences in the arithmetic model. The bit-cost statement
is parametric in an upper bound for each scalar charge. It does not model
the machine code of Lean's integer library. -/
namespace Atlas.Discrepancy.Ellipsoid
open BitModel
variable {I P : Type} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]

def thresholdBits (n p B F : ℕ) := F + n*(p*(B+B+1)+1) + (2+p)

theorem size_threshold (D : Data I P) (ε : ℚ) (B F : ℕ) (hd : encoded B D) (hf : sized F ε) :
    sized (thresholdBits (Fintype.card I) (Fintype.card P) B F) (thresholdQ D ε) := by
  have hr : rankQ D ≤ 2^Fintype.card P := by
    rw [rankQ_spec]
    exact (Matrix.rank_le_card_width _).trans Nat.lt_two_pow_self.le
  exact size_div (size_mul hf (size_sum_all _ fun i =>
    size_sum_all _ fun j => size_sq (hd.1 i j))) (size_mul (by unfold sized;decide : sized 2 3) (size_nat hr))

def rate (n p B E : ℕ) := setupCharge n p + perLeaf n p (limit n p B E)

/-- All four size parameters may themselves be polynomial bounds in the
length of an input. In particular E bounds the bits of 1/η. -/
theorem rate_polynomial {n p B E : ℕ → ℕ}
    (hn : Poly n) (hp : Poly p) (hb : Poly B) (he : Poly E) :
    Poly (fun t => rate (n t) (p t) (B t) (E t)) := by
  simp only [rate,setupCharge,perLeaf,limit,threeBudget,faceCharge,compareCharge,rankCharge,
    boxWork,boxSetupWork,boxOracleWork,boxUpdateWork,postBudget,reduceBudget,pivotCharge,
    scanBudget,iterationBudget,precisionLimit,sq]
  repeat' first | assumption | apply Poly.const | apply Poly.plus | apply Poly.times

theorem heavy_runtime (D : Data I P) (ε η : ℚ) (B E : ℕ) (hd : encoded B D)
    (he : 0 < η) (hp : 1/η ≤ 2^E) (he' : 0 < ε)
    (hr : 0 < ((rowsR D).rank:ℝ)) (hv : 0 < total (rowsR D)) :
    let z := heavyMeasured D ε η
    Binary (liftV z.1) ∧
    (∀ w, Binary w → objective D (liftV z.1) ≤ objective D w + ε*(total (rowsR D)/12) + η) ∧
    z.2 ≤ 2^⌈3*((rowsR D).rank:ℝ)/ε⌉₊ * rate (Fintype.card I) (Fintype.card P) B E := by
  obtain ⟨eq,work⟩ := heavy_measured D ε η B E hd he hp he' hr hv
  obtain ⟨_,hb,ho⟩ := heavySolve_spec D ε η he' he hr hv
  dsimp only
  rw [eq]
  refine ⟨hb,ho,work.trans ?_⟩
  rw [rate,mul_add]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)) _

/-- Convert the measured operations into a bound under any polynomial
upper tariff for the bit cost of a scalar operation. The caller supplies a
cost bound for the implementation and operand widths in use. -/
theorem cost_transfer {n p B E C : ℕ → ℕ}
    (hn : Poly n) (hp : Poly p) (hb : Poly B) (he : Poly E) (hc : Poly C) :
    ∃ q, Poly q ∧ ∀ t r : ℕ, ∀ costs : List ℕ,
      costs.length ≤ 2^r * rate (n t) (p t) (B t) (E t) →
      (∀ a ∈ costs, a ≤ C t) → costs.sum ≤ 2^r * q t := by
  refine ⟨_,(rate_polynomial hn hp hb he).times hc,?_⟩
  intro t r costs h hs
  have aux (l : List ℕ) (hl : ∀ a ∈ l, a ≤ C t) : l.sum ≤ l.length*C t := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.sum_cons,List.length_cons,Nat.succ_mul,add_comm _ (C t)]
      exact Nat.add_le_add (hl _ List.mem_cons_self) (ih (fun x hx => hl _ (List.mem_cons_of_mem _ hx)))
  exact (aux _ hs).trans ((Nat.mul_le_mul_right _ h).trans_eq (Nat.mul_assoc _ _ _))

end Atlas.Discrepancy.Ellipsoid
