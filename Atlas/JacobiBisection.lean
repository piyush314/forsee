import Atlas.StructuredJacobi

/-! Uniform bounds for the rational bisection used in jacobiPlane. No
existence of a rational eigenvalue or rational zero is required. -/
namespace Atlas.Preconditioning.Fold.Structured
open Finset Matrix
open scoped Matrix
variable {k : ℕ}

def UnitLip (f : ℚ → ℚ) (L : ℚ) : Prop :=
  ∀ x y : ℚ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |f x - f y| ≤ L*|x-y|

theorem unit_pow_lip (n : ℕ) : UnitLip (fun t => t^n) n := by
  intro x y hx hx' hy hy'
  induction n with
  | zero => simp
  | succ n ih =>
    have p : |y^n| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hy _)]
      exact pow_le_one₀ hy hy'
    calc
      _ = |x*(x^n-y^n)+y^n*(x-y)| := by dsimp;rw [pow_succ,pow_succ]; congr 1;ring
      _ ≤ |x*(x^n-y^n)|+|y^n*(x-y)| := abs_add_le _ _
      _ ≤ 1*((n:ℚ)*|x-y|)+1*|x-y| := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul (by rwa [abs_of_nonneg hx]) ih (abs_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_right p (abs_nonneg _))
      _ = _ := by push_cast;ring

theorem off_lip {a b d F : ℚ} (ha : |a| ≤ F) (hb : |b| ≤ F) (hd : |d| ≤ F) :
    UnitLip (offPolynomial a b d) (32*F) := by
  intro x y hx hx' hy hy'
  have h2 := unit_pow_lip 2 x y hx hx' hy hy'
  have h3 := unit_pow_lip 3 x y hx hx' hy hy'
  have h4 := unit_pow_lip 4 x y hx hx' hy hy'
  norm_num at h2 h3 h4
  have e1 : |(x^4-y^4) - 6*(x^2-y^2)| ≤ 16*|x-y| := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    norm_num
    linarith
  have e2 : |2*((x-y)-(x^3-y^3))| ≤ 8*|x-y| := by
    rw [abs_mul]
    have t := abs_sub (x-y) (x^3-y^3)
    norm_num
    linarith
  have e3 : |d-a| ≤ 2*F := (abs_sub _ _).trans (by linarith)
  have hF := (abs_nonneg a).trans ha
  calc
    _ = |b*((x^4-y^4) - 6*(x^2-y^2)) + (d-a)*(2*((x-y)-(x^3-y^3)))| := by
      unfold offPolynomial
      congr 1
      ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ F*(16*|x-y|) + 2*F*(8*|x-y|) := by
      rw [abs_mul,abs_mul (d-a)]
      exact add_le_add (mul_le_mul hb e1 (abs_nonneg _) hF)
        (mul_le_mul e3 e2 (abs_nonneg _) (by positivity))
    _ = _ := by ring

theorem crossing_sign {u v w : ℚ} (h : u*v ≤ 0) (e : ¬ u*w ≤ 0) : w*v ≤ 0 := by
  rcases mul_nonpos_iff.mp h with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact mul_nonpos_of_nonneg_of_nonpos (le_of_not_ge fun hw => e
      (mul_nonpos_of_nonneg_of_nonpos hu hw)) hv
  · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge fun hw => e
      (mul_nonpos_of_nonpos_of_nonneg hu hw)) hv

theorem bisection_residual {f : ℚ → ℚ} {L : ℚ} (h : UnitLip f L) (hL : 0 ≤ L)
    (bits : ℕ) (x y : ℚ) (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y)
    (hs : f x * f y ≤ 0) :
    |f (bisectQ f bits x y)| ≤ L * (y-x) / 2^(bits+1) := by
  induction bits generalizing x y with
  | zero =>
    let z := (x+y)/2
    have hz : 0 ≤ z := by unfold z;linarith
    have hz' : z ≤ 1 := by unfold z;linarith
    have hu := h z x hz hz' hx (hxy.trans hy)
    have hv := h z y hz hz' (hx.trans hxy) hy
    rw [abs_of_nonneg (show 0 ≤ z-x by unfold z;linarith),
      show z-x=(y-x)/2 by unfold z;ring] at hu
    rw [abs_of_nonpos (show z-y ≤ 0 by unfold z;linarith),
      show -(z-y)=(y-x)/2 by unfold z;ring] at hv
    change |f z| ≤ L*(y-x)/2^1
    rw [pow_one,abs_le]
    rw [abs_le] at hu hv
    rcases mul_nonpos_iff.mp hs with e|e <;> constructor <;> linarith
  | succ n ih =>
    rw [bisectQ]
    split
    · next e => rw [e,abs_zero];exact div_nonneg (mul_nonneg hL (sub_nonneg.mpr hxy)) (by positivity)
    split
    · next he =>
      refine (ih x _ hx (by linarith) (by linarith) he).trans_eq ?_
      rw [pow_succ _ (n+1)]
      ring
    · next he =>
      refine (ih _ y (by linarith) hy (by linarith) (crossing_sign hs he)).trans_eq ?_
      rw [pow_succ _ (n+1)]
      ring

theorem off_bisect {a b d F : ℚ} (ha : |a| ≤ F) (hb : |b| ≤ F) (hd : |d| ≤ F)
    (bits : ℕ) :
    |offPolynomial a b d (bisectQ (offPolynomial a b d) bits 0 1)| ≤ 16*F / 2^bits := by
  have hf := (abs_nonneg a).trans ha
  have hs : offPolynomial a b d 0 * offPolynomial a b d 1 ≤ 0 := by
    unfold offPolynomial
    ring_nf
    nlinarith [sq_nonneg b]
  refine (bisection_residual (off_lip ha hb hd) (by positivity)
    bits 0 1 le_rfl le_rfl zero_le_one hs).trans_eq ?_
  rw [pow_succ]
  ring

end Atlas.Preconditioning.Fold.Structured
