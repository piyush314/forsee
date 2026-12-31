import Atlas.BitCostScalar

/-! A uniform scalar tariff derived from the networks. The upper bound is
a sum of distinct prices, so it can overestimate a particular opcode.
Results apply to scalar call lists in the counted solver model. They
exclude host runtime, control-flow dispatch, data movement and indexing. -/
namespace Atlas.Discrepancy.BitCost
open BitModel Ellipsoid

set_option maxHeartbeats 1000000 in
theorem allowance_cubic (n : ℕ) :
    allowance n = 3140*n^3 + 10861*n^2 + 11836*n + 4153 := by
  simp only [allowance, plusPrice, minusPrice, minPrice, snapPrice, rootPrice, timesPrice, ceilPrice, floorPrice, negPrice, sAddPrice, normalizePrice, positivePrice, gcdPrice, stepPrice, sqrtPrice, logPrice, mulPrice, divPrice]
  ring

theorem allowance_poly : Poly allowance := by
  have h : allowance = (fun n => 3140*n^3 + 10861*n^2 + 11836*n + 4153) :=
    funext allowance_cubic
  rw [h]
  simp only [pow_succ,pow_zero,mul_one]
  repeat' first | exact Poly.var | apply Poly.const | apply Poly.plus | apply Poly.times

def gateBill (n : ℕ) (s : List Op) := (s.map (fun o => (evaluate n o).gates)).sum

def outputs (n : ℕ) (s : List Op) := s.map (fun o => (evaluate n o).out)

theorem trace_spec (n : ℕ) (s : List Op) (h : ∀ o ∈ s, legal n o) :
    outputs n s = s.map reference ∧
    gateBill n s = (s.map (gateCount n)).sum ∧
    gateBill n s ≤ s.length * allowance n := by
  unfold outputs gateBill
  induction s with
  | nil => simp
  | cons a l ih =>
    obtain ⟨f,g⟩ := scalar_spec n a (h _ List.mem_cons_self)
    obtain ⟨he,hg,hu⟩ := ih (fun o ho => h _ (List.mem_cons_of_mem _ ho))
    simp only [List.map_cons,List.sum_cons,List.length_cons,he,f,g,Nat.succ_mul]
    exact ⟨trivial,congrArg (gateCount n a + ·) hg,
      (Nat.add_le_add (charge_le n a) hu).trans_eq (add_comm _ _)⟩

/-- Discharge the external scalar-cost function in SolverRates.cost_transfer.
The caller only supplies a bit-width bound and the number of calls. -/
theorem bit_transfer {n p B E W : ℕ → ℕ}
    (hn : Poly n) (hp : Poly p) (hb : Poly B) (he : Poly E) (hw : Poly W) :
    ∃ q, Poly q ∧ ∀ t r : ℕ, ∀ calls : List Op,
      calls.length ≤ 2^r * rate (n t) (p t) (B t) (E t) →
      (∀ o ∈ calls, legal (W t) o) →
      outputs (W t) calls = calls.map reference ∧ gateBill (W t) calls ≤ 2^r * q t := by
  obtain ⟨q,hq,h⟩ := cost_transfer hn hp hb he (allowance_poly.subst hw)
  refine ⟨q,hq,?_⟩
  intro t r calls len well
  have s := trace_spec (W t) calls well
  refine ⟨s.1,?_⟩
  rw [s.2.1]
  apply h t r _ (by simpa only [List.length_map] using len)
  intro a ha
  obtain ⟨o,_,rfl⟩ := List.mem_map.mp ha
  exact charge_le _ o

variable {I P : Type} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]

/-- Bit budget for a scalar trace of Algorithm 3 within the measured
execution counter, for any valid width n. -/
theorem measured_gate_bound (D : Data I P) (η : ℚ) (B E : ℕ) (hd : encoded B D)
    (he : 0 < η) (hp : 1/η ≤ 2^E) (n : ℕ) (calls : List Op)
    (len : calls.length ≤ (measuredThree D η).2) (hw : ∀ o ∈ calls, legal n o) :
    let m := Fintype.card I
    let p := Fintype.card P
    gateBill n calls ≤ threeBudget m p (limit m p B E) * allowance n :=
  (trace_spec n calls hw).2.2.trans
    (Nat.mul_le_mul_right _ (len.trans (measured_three D η B E hd he hp).2))

/-- Bit budget for a heavy-row trace. The branch factor is unchanged. -/
theorem heavy_gate_bound (D : Data I P) (ε η : ℚ) (B E : ℕ) (hd : encoded B D)
    (he : 0 < η) (hp : 1/η ≤ 2^E) (he' : 0 < ε)
    (hr : 0 < ((rowsR D).rank:ℝ)) (hv : 0 < total (rowsR D))
    (n : ℕ) (calls : List Op) (len : calls.length ≤ (heavyMeasured D ε η).2)
    (hw : ∀ o ∈ calls, legal n o) :
    gateBill n calls ≤ 2^⌈3*((rowsR D).rank:ℝ)/ε⌉₊ *
      (rate (Fintype.card I) (Fintype.card P) B E * allowance n) := by
  have h := (heavy_runtime D ε η B E hd he hp he' hr hv).2.2
  rw [← Nat.mul_assoc]
  exact (trace_spec n calls hw).2.2.trans (Nat.mul_le_mul_right _ (len.trans h))

end Atlas.Discrepancy.BitCost
