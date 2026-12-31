import Atlas.HWScalar

/-! Rank-one elimination for a positive quadratic form. All bounds are
restricted to the current finite set of coordinates. -/
noncomputable section
namespace Atlas.Preconditioning.HW
open Finset
variable {K : Type*}

def mag (s : Finset K) (x : K → ℝ) := ∑ i ∈ s, x i ^ 2
def pair (s : Finset K) (x y : K → ℝ) := ∑ i ∈ s, x i * y i
def quad (s : Finset K) (A : K → K → ℝ) (x : K → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, A i j * x i * x j

def diagSum (s : Finset K) (A : K → K → ℝ) := ∑ i ∈ s, A i i
def sqSum (s : Finset K) (A : K → K → ℝ) := ∑ i ∈ s, ∑ j ∈ s, (A i j)^2

def raiseKernel (A : K → K → ℝ) (v : K → ℝ) (c : ℝ) :=
  fun i j => A i j + c*v i*v j

structure Bounded (s : Finset K) (A : K → K → ℝ) (r : ℝ) : Prop where
  symm : ∀ i j, A i j = A j i
  psd : ∀ x, 0 ≤ quad s A x
  cap : ∀ x, quad s A x ≤ r * mag s x

theorem mag_nonneg (s : Finset K) (x : K → ℝ) : 0 ≤ mag s x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem quad_raise (s : Finset K) (A : K → K → ℝ) (v x : K → ℝ) (c : ℝ) :
    quad s (raiseKernel A v c) x = quad s A x + c * pair s v x ^ 2 := by
  unfold quad raiseKernel pair
  rw [sq, sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem diag_raise (s : Finset K) (A : K → K → ℝ) (v : K → ℝ) (c : ℝ) :
    diagSum s (raiseKernel A v c) = diagSum s A + c * mag s v := by
  unfold diagSum raiseKernel mag
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem sq_raise (s : Finset K) (A : K → K → ℝ) (v : K → ℝ) (c : ℝ) :
    sqSum s (raiseKernel A v c) = sqSum s A + 2*c*quad s A v + c^2*mag s v ^ 2 := by
  unfold sqSum raiseKernel quad mag
  rw [sq (∑ i ∈ s, v i ^ 2),sum_mul,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

variable [DecidableEq K] {s : Finset K} {k : K} {A : K → K → ℝ} {r c : ℝ}

theorem split_quad (hk : k ∉ s) (hs : ∀ i j, A i j = A j i) (x : K → ℝ) :
    quad (insert k s) A x = quad s A x + (A k k * x k ^ 2 + 2 * pair s (A k) x * x k) := by
  unfold quad pair
  simp only [sum_insert hk]
  rw [sum_add_distrib]
  have e₁ : (∑ j ∈ s, A k j * x k * x j) = (∑ j ∈ s, A k j * x j) * x k := by
    rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
  have e₂ : (∑ i ∈ s, A i k * x i * x k) = (∑ i ∈ s, A k i * x i) * x k := by
    rw [sum_mul]; exact sum_congr rfl fun i _ => by rw [hs i k]
  rw [e₁,e₂];ring

theorem split_sq (hk : k ∉ s) (hs : ∀ i j, A i j = A j i) :
    sqSum (insert k s) A = sqSum s A + (A k k)^2 + 2 * mag s (A k) := by
  unfold sqSum mag
  simp only [sum_insert hk]
  rw [sum_add_distrib]
  have e : (∑ i ∈ s, A i k ^ 2) = ∑ i ∈ s, A k i ^ 2 :=
    sum_congr rfl fun i _ => by rw [hs i k]
  rw [e];ring

/-- Test a vector with an arbitrary value in the pivot slot. -/
theorem pivot_test (hk : k ∉ s) (ha : Bounded (insert k s) A r) (x : K → ℝ) (t : ℝ) :
    0 ≤ quad s A x + (A k k*t^2 + 2*pair s (A k) x * t) ∧
    quad s A x + (A k k*t^2 + 2*pair s (A k) x * t) ≤ r * (t^2 + mag s x) := by
  let y := Function.update x k t
  have ey (i : K) (hi : i ∈ s) : y i = x i := Function.update_of_ne (by rintro rfl; contradiction) _ _
  have q : quad s A y = quad s A x :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [ey i hi,ey j hj]
  have p : pair s (A k) y = pair s (A k) x := sum_congr rfl fun i hi => by rw [ey i hi]
  have m : mag s y = mag s x := sum_congr rfl fun i hi => by rw [ey i hi]
  have u := And.intro (ha.psd y) (ha.cap y)
  rw [split_quad hk ha.symm, q,p,show mag (insert k s) y = y k ^ 2 + mag s y from
    sum_insert hk,m, show y k = t from Function.update_self _ _ _] at u
  exact u

theorem pivot_diagonal (hk : k ∉ s) (ha : Bounded (insert k s) A r) :
    0 ≤ A k k ∧ A k k ≤ r := by
  simpa [mag,pair,quad] using pivot_test hk ha (fun _ => 0) 1

theorem pivot_residual (hk : k ∉ s) (ha : Bounded (insert k s) A r) : Bounded s A r := by
  have h (x : K → ℝ) : 0 ≤ quad s A x ∧ quad s A x ≤ r*mag s x := by
    simpa using pivot_test hk ha x 0
  exact ⟨ha.symm,fun x => (h x).1,fun x => (h x).2⟩

theorem pivot_column (hk : k ∉ s) (ha : Bounded (insert k s) A r) (hr : 0 < r) :
    mag s (A k) ≤ r^2 := by
  have h := (pivot_test hk ha (A k) r).2
  rw [show pair s (A k) (A k) = mag s (A k) by simp [pair,mag,sq]] at h
  apply le_of_mul_le_mul_left _ hr
  nlinarith only [h, (pivot_residual hk ha).psd (A k),
    mul_nonneg (pivot_diagonal hk ha).1 (sq_nonneg r)]

theorem pivot_update (hk : k ∉ s) (ha : Bounded (insert k s) A r)
    (hc : 0 ≤ c) (small : 4*c*r = 1) : Bounded s (raiseKernel A (A k) c) r := by
  refine ⟨fun i j => by unfold raiseKernel; rw [ha.symm i j];ring,fun x => ?_,fun x => ?_⟩
  · rw [quad_raise]
    exact add_nonneg ((pivot_residual hk ha).psd x) (mul_nonneg hc (sq_nonneg _))
  rw [quad_raise]
  let v := pair s (A k) x
  have b := (pivot_test hk ha x (c*v)).2
  change quad s A x + (A k k*(c*v)^2 + 2*v*(c*v)) ≤ _ at b
  change quad s A x + c*v^2 ≤ _
  have e := congrArg (fun z : ℝ => z * (c * v^2)) small
  dsimp only at e
  nlinarith only [b,e,mul_nonneg (pivot_diagonal hk ha).1 (sq_nonneg (c*v)),
    mul_nonneg hc (sq_nonneg v)]

/-- The trace penalty for the updated kernel pays for the linear MGF tilt.
The loss in squared Frobenius energy pays for this penalty and the diagonal term. -/
theorem pivot_budget (hk : k ∉ s) (ha : Bounded (insert k s) A r)
    (hc : 0 ≤ c) (hr : 0 < r) (small : 4*c*r = 1) :
    let B := raiseKernel A (A k) c
    A k k + c*(A k k)^2 + (diagSum s B + c*sqSum s B) ≤
      diagSum (insert k s) A + c*sqSum (insert k s) A := by
  intro B
  let m := mag s (A k)
  have hm : 0 ≤ m := mag_nonneg _ _
  have hq : 2*c*quad s A (A k) ≤ m/2 := by
    have e : 4*c*r*m = m := by rw [small,one_mul]
    linarith only [e,mul_le_mul_of_nonneg_left ((pivot_residual hk ha).cap (A k)) hc]
  have hs : c^2*m^2 ≤ m/16 := by
    have e : (4*c*r)^2 * m = m := by rw [small,one_pow,one_mul]
    have le : m ≤ r^2 := pivot_column hk ha hr
    nlinarith only [e,mul_le_mul_of_nonneg_right le (mul_nonneg (sq_nonneg c) hm)]
  have up : sqSum s B ≤ sqSum s A + m := by
    unfold B
    rw [sq_raise]
    change sqSum s A + 2*c*quad s A (A k) + c^2*m^2 ≤ _
    linarith
  rw [split_sq hk ha.symm,show diagSum (insert k s) A = A k k + diagSum s A from sum_insert hk]
  unfold B
  rw [diag_raise]
  dsimp [B,m] at up
  linarith only [mul_le_mul_of_nonneg_left up hc]

end Atlas.Preconditioning.HW
