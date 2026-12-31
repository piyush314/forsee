import Atlas.RoundingExtensions
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# A rounded ellipsoid method for box least squares

The shape Q is described by its support function. Membership is the family of
inequalities (z·(x−c))² ≤ zᵀQz. This avoids taking an inverse at each step.
The only square roots required by the search are approximate rational ones.
-/
noncomputable section
namespace Atlas.Discrepancy.Ellipsoid
open Finset Matrix Real
open scoped Matrix
variable {I : Type*} [Fintype I]

def lengthSq (x : I → ℝ) := x ⬝ᵥ x

def form (Q : Matrix I I ℝ) (z : I → ℝ) := z ⬝ᵥ Q *ᵥ z

def inside (Q : Matrix I I ℝ) (c x : I → ℝ) := ∀ z, (z ⬝ᵥ (x-c))^2 ≤ form Q z

theorem len_sum (x : I → ℝ) : lengthSq x = ∑ i, x i ^ 2 := by
  simp only [lengthSq,dotProduct,sq]

theorem len_nn (x : I → ℝ) : 0 ≤ lengthSq x := by
  rw [len_sum]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem len_pos {x : I → ℝ} (h : x ≠ 0) : 0 < lengthSq x :=
  lt_of_le_of_ne (len_nn _) (Ne.symm (mt dotProduct_self_eq_zero.mp h))

theorem pd_of_lower {Q : Matrix I I ℝ} (h : Q.IsHermitian)
    {m : ℝ} (hm : 0 < m) (hQ : ∀ z, m * lengthSq z ≤ form Q z) : Q.PosDef := by
  refine ⟨h,fun z hz => ?_⟩
  simpa only [star_trivial] using lt_of_lt_of_le (mul_pos hm (len_pos hz)) (hQ z)

theorem form_sub (Q R : Matrix I I ℝ) (z : I → ℝ) :
    form (Q-R) z = form Q z - form R z := by
  simp only [form, sub_mulVec, dotProduct_sub]

theorem form_scale (Q : Matrix I I ℝ) (u : ℝ) (z : I → ℝ) :
    form (u • Q) z = u * form Q z := by
  simp only [form, mulVec, dotProduct, smul_apply, smul_eq_mul, ← mul_assoc, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem form_outer (v z : I → ℝ) : form (vecMulVec v v) z = (z ⬝ᵥ v)^2 := by
  have h : vecMulVec v v *ᵥ z = (v ⬝ᵥ z) • v := by
    funext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,sum_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [form,h,dotProduct_smul,smul_eq_mul,dotProduct_comm v,sq]

theorem form_symm {Q : Matrix I I ℝ} (h : Q.IsHermitian) (v z : I → ℝ) :
    v ⬝ᵥ Q *ᵥ z = z ⬝ᵥ Q *ᵥ v := by
  have hs : Qᵀ = Q := by rw [← conjTranspose_eq_transpose_of_trivial];exact h
  rw [dotProduct_mulVec, ← mulVec_transpose,hs,dotProduct_comm]

theorem form_congruent (A Q : Matrix I I ℝ) (z : I → ℝ) :
    form (Aᴴ * Q * A) z = form Q (A *ᵥ z) := by
  rw [conjTranspose_eq_transpose_of_trivial,form,← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, ← mulVec_transpose,transpose_transpose]
  rfl

variable [DecidableEq I]

theorem det_lower {Q : Matrix I I ℝ} (h : Q.IsHermitian)
    {m : ℝ} (hm : 0 ≤ m) (hQ : ∀ z, m * lengthSq z ≤ form Q z) :
    m ^ Fintype.card I ≤ Q.det := by
  rw [h.det_eq_prod_eigenvalues]
  have hs (i : I) : m ≤ h.eigenvalues i := by
    let v : I → ℝ := (h.eigenvectorBasis i : I → ℝ)
    have vn : lengthSq v = 1 := by
      have e := h.eigenvectorBasis.orthonormal.norm_eq_one i
      rw [EuclideanSpace.norm_eq] at e
      simp only [Real.norm_eq_abs,sq_abs] at e
      rw [len_sum]
      exact (Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))).symm.trans
        (by rw [show √(∑ j, v j ^ 2) = 1 from e];norm_num)
    have e : Q *ᵥ v = h.eigenvalues i • v := h.mulVec_eigenvectorBasis i
    have g := hQ v
    rw [vn,mul_one,form,e,dotProduct_smul,smul_eq_mul,show v ⬝ᵥ v = 1 from vn,mul_one] at g
    exact g
  simpa using (prod_le_prod (s := univ) (f := fun _ : I => m) (g := h.eigenvalues)
    (fun _ _ => hm) (fun i _ => hs i))

/-- Determinant monotonicity, by the positive square root of the smaller shape. -/
theorem det_order {Q R : Matrix I I ℝ} (hQ : Q.PosDef) (hR : R.IsHermitian)
    (h : ∀ z, form Q z ≤ form R z) : Q.det ≤ R.det := by
  let B := hQ.posSemidef.sqrt
  have hb : Bᴴ * B = Q := by
    rw [show Bᴴ = B from hQ.posSemidef.posSemidef_sqrt.isHermitian]
    exact hQ.posSemidef.sqrt_mul_self
  have hu : IsUnit B.det := by
    have e : B.det * B.det = Q.det := by rw [← det_mul,hQ.posSemidef.sqrt_mul_self]
    exact isUnit_iff_ne_zero.mpr (fun he => hQ.det_pos.ne' (by rw [← e,he,zero_mul]))
  let A := B⁻¹
  have ea : Aᴴ * Q * A = 1 := by
    rw [← hb,← Matrix.mul_assoc,Matrix.mul_assoc,← conjTranspose_mul,
      show B * A = 1 from mul_nonsing_inv B hu,conjTranspose_one,one_mul]
  have d : 1 ≤ (Aᴴ * R * A).det := by
    have hr := isHermitian_conjTranspose_mul_mul A hR
    have le (z : I → ℝ) : 1 * lengthSq z ≤ form (Aᴴ * R * A) z := by
      have hh := h (A *ᵥ z)
      rw [← form_congruent, ← form_congruent, ea] at hh
      simpa [form,lengthSq] using hh
    simpa using det_lower hr zero_le_one le
  have one := congrArg Matrix.det ea
  rw [det_mul,det_mul,det_one] at one
  rw [det_mul,det_mul] at d
  calc
    _ = Q.det * 1 := by ring
    _ ≤ Q.det * ((Aᴴ.det * R.det) * A.det) := mul_le_mul_of_nonneg_left d hQ.det_pos.le
    _ = (Aᴴ.det * Q.det * A.det) * R.det := by ring
    _ = _ := by rw [one,one_mul]

def shape (Q : Matrix I I ℝ) (v : I → ℝ) (a t : ℝ) :=
  a • Q - t • vecMulVec v v

omit [DecidableEq I] in
theorem form_shape (Q : Matrix I I ℝ) (v : I → ℝ) (a t : ℝ) (z : I → ℝ) :
    form (shape Q v a t) z = a * form Q z - t * (z ⬝ᵥ v)^2 := by
  rw [shape,form_sub,form_scale,form_scale,form_outer]

omit [DecidableEq I] [Fintype I] in
theorem shape_symm {Q : Matrix I I ℝ} (h : Q.IsHermitian) (v : I → ℝ) (a t : ℝ) :
    (shape Q v a t).IsHermitian := by
  unfold IsHermitian
  ext i j
  simp only [shape,conjTranspose_apply,star_trivial,Matrix.sub_apply,smul_apply,
    smul_eq_mul, vecMulVec_apply]
  rw [show Q j i = Q i j by simpa using h.apply i j,mul_comm (v j)]

theorem shape_det (Q : Matrix I I ℝ) (g : I → ℝ) (a t r : ℝ) (ha : a ≠ 0) :
    (shape Q (r⁻¹ • (Q *ᵥ g)) a t).det =
      a ^ Fintype.card I * (Q.det * (1 - t / a * (form Q g / r^2))) := by
  let v := r⁻¹ • (Q *ᵥ g)
  let u := (-t / a * r⁻¹) • g
  have eq : shape Q v a t =
      a • (Q * (1 + replicateCol Unit u * replicateRow Unit v)) := by
    rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc]
    have h : Q * replicateCol Unit u = replicateCol Unit (Q *ᵥ u) := by
      ext i j
      rfl
    rw [h,show Q *ᵥ u = (-t / a * r⁻¹) • (Q *ᵥ g) by rw [show u = _ from rfl,mulVec_smul]]
    ext i j
    simp only [shape,Matrix.sub_apply,Matrix.add_apply,smul_apply,smul_eq_mul,
      Matrix.mul_apply,Fintype.sum_unique,replicateCol_apply,replicateRow_apply,
      vecMulVec_apply, Pi.smul_apply,v]
    generalize r⁻¹ = v0
    field_simp [ha]
    ring
  change (shape Q v a t).det = _
  rw [eq,det_smul,det_mul,det_one_add_replicateCol_mul_replicateRow]
  dsimp only [u,v]
  rw [dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,dotProduct_comm (Q *ᵥ g)]
  unfold form
  simp only [div_eq_mul_inv,inv_pow]
  ring


/-- Shrinkage survives both the rough normalizer and matrix rounding. -/
theorem shape_contract (Q : Matrix I I ℝ) (hQ : Q.PosDef) (g : I → ℝ) (r t : ℝ)
    (hl : 1/4 ≤ form Q g / r^2) (ht : 0 < t) (hn : t * Fintype.card I = 1/256)
    (ht' : t ≤ 1/256) :
    (shape Q (r⁻¹ • (Q *ᵥ g)) (1+17*t^2) t).det ≤ exp (-t/32) * Q.det := by
  let a := 1+17*t^2
  have ha : 0 < a := by unfold a; positivity
  have ha2 : a ≤ 2 := by unfold a; nlinarith
  have p : t / 8 ≤ t / a * (form Q g / r^2) := by
    have e : t / 2 ≤ t / a := div_le_div_of_nonneg_left ht.le ha ha2
    exact (show t / 8 = t / 2 * (1/4) by ring).trans_le (mul_le_mul e hl (by norm_num) (by positivity))
  have q : a ^ Fintype.card I ≤ exp ((Fintype.card I:ℝ) * (17*t^2)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ ha.le (by simpa [a,add_comm] using Real.add_one_le_exp (17*t^2)) _
  have b : 1 - t / a * (form Q g / r^2) ≤ exp (-t/8) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  rw [shape_det _ _ _ _ _ ha.ne',mul_comm Q.det,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hQ.det_pos.le
  exact (mul_le_mul_of_nonneg_left b (pow_nonneg ha.le _)).trans
    ((mul_le_mul_of_nonneg_right q (exp_pos _).le).trans (by
      rw [← exp_add,exp_le_exp]
      nlinarith [congrArg (fun x => x*t) hn]))

omit [DecidableEq I] in
theorem projected_form {Q : Matrix I I ℝ} (hQ : Q.IsHermitian)
    (z u : I → ℝ) (hu : form Q u ≤ 1) :
    let B := z ⬝ᵥ Q *ᵥ u
    form Q (z-B • u) ≤ form Q z - B^2 := by
  intro B
  have h := mul_le_mul_of_nonneg_left hu (sq_nonneg B)
  unfold form at *
  rw [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,smul_dotProduct,
    dotProduct_sub,dotProduct_smul,dotProduct_smul,form_symm hQ u z]
  simp only [smul_eq_mul]
  change z ⬝ᵥ Q *ᵥ z - B*B - B*(B - B*(u ⬝ᵥ Q *ᵥ u)) ≤ _
  linarith

omit [DecidableEq I] in
theorem support_change {Q : Matrix I I ℝ} (hQ : Q.IsHermitian)
    (x c u z : I → ℝ) (hu : form Q u ≤ 1)
    (hx : inside Q c x) (hcut : u ⬝ᵥ (x-c) ≤ 0) :
    let A := z ⬝ᵥ (x-c)
    let B := z ⬝ᵥ Q *ᵥ u
    B^2 ≤ form Q z ∧ (0 ≤ A*B → A^2 + B^2 ≤ form Q z) := by
  intro A B
  have h := (hx _).trans (projected_form hQ z u hu)
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul] at h
  change (A - B * (u ⬝ᵥ (x-c)))^2 ≤ form Q z - B^2 at h
  refine ⟨by linarith [sq_nonneg (A - B * (u ⬝ᵥ (x-c)))],fun he => ?_⟩
  linarith [mul_nonpos_of_nonneg_of_nonpos he hcut,sq_nonneg (B * (u ⬝ᵥ (x-c)))]

theorem center_ideal (A B U t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/4)
    (ha : A^2 ≤ U) (hb : B^2 ≤ U) (h : 0 ≤ A*B → A^2+B^2 ≤ U) :
    (A + t*B)^2 ≤ (1+3*t^2)*U - t*B^2 := by
  have u0 : 0 ≤ U := (sq_nonneg A).trans ha
  have et := mul_le_mul_of_nonneg_left hb (sq_nonneg t)
  have ea := mul_le_mul_of_nonneg_left ha (sq_nonneg t)
  rcases le_total 0 (A*B) with e|e
  · linarith only [h e, sq_nonneg (t*A-B/2), mul_le_mul_of_nonneg_right ht' (sq_nonneg B),
      mul_nonneg (sq_nonneg t) u0,ea,et,sq_nonneg B]
  by_cases hz : 2*A*B + B^2 ≤ 0
  · linarith only [ha,et,mul_nonneg (sq_nonneg t) u0,mul_nonpos_of_nonneg_of_nonpos ht.le hz]
  have sm : (2*A*B)^2 < (B^2)^2 := by
    apply sq_lt_sq.mpr
    rw [abs_of_nonpos (by linarith : 2*A*B ≤ 0),abs_of_nonneg (sq_nonneg B)]
    linarith
  have hh : 4*A^2 ≤ B^2 := by
    by_contra! hc
    linarith only [sm,mul_le_mul_of_nonneg_right hc.le (sq_nonneg B)]
  linarith only [hh,hb,et,mul_nonneg (sq_nonneg t) u0,
    mul_nonpos_of_nonneg_of_nonpos ht.le e,mul_le_mul_of_nonneg_right ht' (sq_nonneg B),sq_nonneg B]

theorem center_error (A B U t d : ℝ) (ht : 0 < t) (ht' : t ≤ 1/4)
    (hu : 0 ≤ U) (h : (A + t*B)^2 ≤ (1+3*t^2)*U - t*B^2)
    (hd : d^2 ≤ t^4*U) : (A+t*B-d)^2 ≤ (1+15*t^2)*U - t*B^2 := by
  have h2 : (A+t*B)^2 ≤ 2*U := by
    have tmp : 3*t^2 ≤ 1 := by nlinarith
    linarith only [h,mul_nonneg ht.le (sq_nonneg B),mul_le_mul_of_nonneg_right tmp hu]
  have hpow : t^2 ≤ 1 := by nlinarith
  have h3 : d^2 ≤ t^2*U := by
    exact hd.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg t]) hu)
  have h4 : -(2*(A+t*B)*d) ≤ 3*t^2*U := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ t^4 by positivity),hd,
      sq_nonneg (t^2*(A+t*B) + d)]
  linarith only [h,h3,h4,mul_nonneg (sq_nonneg t) hu]

omit [DecidableEq I] in
theorem sum_abs_sq (z : I → ℝ) :
    (∑ i, |z i|)^2 ≤ Fintype.card I * lengthSq z := by
  simpa [len_sum] using sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => |z i|)

omit [DecidableEq I] in
theorem dot_error_bound (z e : I → ℝ) (h : ℝ) (he : ∀ i, |e i| ≤ h) :
    (z ⬝ᵥ e)^2 ≤ Fintype.card I * h^2 * lengthSq z := by
  have b : |z ⬝ᵥ e| ≤ (∑ i, |z i|)*h := by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
  have e' := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs,mul_pow] at e'
  exact e'.trans ((mul_le_mul_of_nonneg_right (sum_abs_sq z) (sq_nonneg h)).trans_eq (by ring))

omit [DecidableEq I] in
theorem form_error_bound (Q R : Matrix I I ℝ) (h : ℝ) (hh : 0 ≤ h)
    (he : ∀ i j, |Q i j - R i j| ≤ h) (z : I → ℝ) :
    |form Q z - form R z| ≤ Fintype.card I * h * lengthSq z := by
  rw [← form_sub]
  calc
    _ ≤ ∑ i, ∑ j, |z i| * (h * |z j|) := by
      simp only [form,mulVec,dotProduct,mul_sum,Matrix.sub_apply]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (he i j) (abs_nonneg _)) (abs_nonneg _)
    _ = (∑ i, |z i|)^2 * h := by simp only [← mul_sum,← sum_mul];ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (sum_abs_sq z) hh).trans_eq (by ring)

end Atlas.Discrepancy.Ellipsoid
