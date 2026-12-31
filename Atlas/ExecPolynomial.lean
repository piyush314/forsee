import Atlas.ExecSolvers

/-! Polynomial bounds in a single input size, rather than a family of
unspecified trace or tariff bounds. -/
namespace Atlas.Discrepancy.Execution
open Ellipsoid BitCost BitModel

def threeGates (n p s : ℕ) := threeLimit n p s s * allowance (threeWidth n p s s s)
def perFaceGates (n p s : ℕ) := heavyLimit n p s s * allowance (heavyWidth n p s s s)

def ResourcePoly (f : ℕ → ℕ → ℕ → ℕ) :=
  ∀ {n p s : ℕ → ℕ}, Poly n → Poly p → Poly s → Poly (fun t => f (n t) (p t) (s t))

theorem limit_rate {n p s : ℕ → ℕ} (hn : Poly n) (hp : Poly p) (hs : Poly s) :
    Poly (fun t => limit (n t) (p t) (s t) (s t)) := by
  simp only [limit,iterationBudget,precisionLimit,sq]
  repeat' first | assumption | apply Poly.const | apply Poly.plus | apply Poly.times

theorem start_rate {n p s : ℕ → ℕ} (hn : Poly n) (hp : Poly p) (hs : Poly s) :
    Poly (fun t => startBits (n t) (p t) (s t) (s t)) :=
  ((Poly.const 17).plus ((Poly.const 4).times hn)).plus
    ((Poly.const 2).times (limit_rate hn hp hs))

theorem three_poly : ResourcePoly threeGates := by
  intro n p s hn hp hs
  have ht := limit_rate hn hp hs
  have hw := (boxWidth_poly hn hp ht hs hs).plus (postWidth_poly hn hp hs (start_rate hn hp hs))
  exact ((boxLimit_poly hn hp ht).plus (postLimit_poly hn hp)).times (allowance_poly.subst hw)

theorem output_rate {n p s : ℕ → ℕ} (hn : Poly n) (hp : Poly p) (hs : Poly s) :
    Poly (fun t => returnBits (n t) (p t) (s t) (s t)) := by
  have hx := start_rate hn hp hs
  have hm := Post.pivot_poly hn hp hs
  have hd := hn.times ((hm.plus (hm.times hn)).plus hn)
  exact (hx.plus (hx.times hn)).plus (hn.times (hd.plus (.const 2)))

theorem heavy_poly : ResourcePoly perFaceGates := by
  intro n p s hn hp hs
  have ht := limit_rate hn hp hs
  have hx := (hs.plus (hn.times (hs.plus (.const 1)))).plus (.const 1)
  have hi := (((rankLimit_poly hn hp).plus (hn.times (hp.times (.const 2)))).plus
      (hn.plus (.const 3))).plus hn
  have hl := ((hp.times (hn.plus (.const 1))).plus (boxLimit_poly hn hp ht)).plus
    (postLimit_poly hn hp)
  have hc := hi.plus (hl.plus ((chooseLimit_poly hn hp).plus (.const 1)))
  have hf := ((hx.plus (.const 1)).plus (boxWidth_poly hn hp ht hx hs)).plus
    (postWidth_poly hn hp hs (start_rate hn hp hs))
  have he := hp.times ((hs.plus hs).plus (.const 1))
  have ha := (hs.plus (hn.times (he.plus (.const 1)))).plus ((Poly.const 2).plus hn)
  have hiw := (((rankWidth_poly hn hp hs).plus ha).plus he).plus (.const 1)
  have hr := output_rate hn hp hs
  have hy := (hs.plus (hn.times ((hr.plus hs).plus (.const 1)))).plus (.const 1)
  have hw := (hf.plus ((hp.times ((hy.plus hy).plus (.const 1))).plus (.const 1))).plus
    (hn.plus (.const 1))
  exact hc.times (allowance_poly.subst (hiw.plus hw))

theorem ResourcePoly.diagonal {f} (h : ResourcePoly f) : Poly (fun t => f t t t) :=
  h .var .var .var

theorem ResourcePoly.bound {f} (h : ResourcePoly f) {n p s : ℕ} (hn : n ≤ s) (hp : p ≤ s) :
    f n p s ≤ f s s s := by
  have u := h ((Poly.const n).plus ((Poly.const (s-n)).times .var))
    ((Poly.const p).plus ((Poly.const (s-p)).times .var)) (.const s)
  simpa only [mul_zero,add_zero,mul_one,Nat.add_sub_of_le hn,Nat.add_sub_of_le hp] using
    u.mono (show (0:ℕ) ≤ 1 by decide)

def threePolynomial (s : ℕ) := threeGates s s s
def heavyPolynomial (s : ℕ) := perFaceGates s s s

theorem three_polynomial : Poly threePolynomial := three_poly.diagonal
theorem heavy_polynomial : Poly heavyPolynomial := heavy_poly.diagonal

end Atlas.Discrepancy.Execution
