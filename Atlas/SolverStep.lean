import Atlas.SolverGeometry

/-! One ellipsoid cut, including the effects of directed grid rounding. -/
noncomputable section
namespace Atlas.Discrepancy.Ellipsoid
open Finset Matrix Real
open scoped Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- In addition to containment, certify lower and upper eigenvalue bounds,
determinant contraction and the size of each center displacement. -/
theorem certify_step (Q Q' : Matrix I I ℝ) (c c' g : I → ℝ) (t r h m M : ℝ)
    (ht : 0 < t) (ht' : t ≤ 1/256) (hn : t * Fintype.card I = 1/256)
    (hr : 0 < r) (hrl : r^2 ≤ 4 * form Q g) (hru : form Q g ≤ r^2)
    (hm : 0 < m) (hQ : Q.IsHermitian)
    (lo : ∀ z, m * lengthSq z ≤ form Q z) (up : ∀ z, form Q z ≤ M * lengthSq z)
    (hh : 0 ≤ h) (hh1 : Fintype.card I * h ≤ t^2 * m)
    (hh2 : Fintype.card I * h^2 ≤ t^4 * m)
    (hQ' : Q'.IsHermitian)
    (gridQ : ∀ i j, |Q' i j - shape Q (r⁻¹ • (Q *ᵥ g)) (1+16*t^2) t i j| ≤ h)
    (gridc : ∀ i, |c' i - (c i - t*(r⁻¹*(Q *ᵥ g) i))| ≤ h) :
    (∀ z, m / 2 * lengthSq z ≤ form Q' z) ∧
    (∀ z, form Q' z ≤ 2 * M * lengthSq z) ∧
    Q'.det ≤ exp (-t/32) * Q.det ∧
    (∀ x, inside Q c x → g ⬝ᵥ (x-c) ≤ 0 → inside Q' c' x) ∧
    (∀ z, (z ⬝ᵥ (c'-c))^2 ≤ 4 * M * lengthSq z) := by
  let u := r⁻¹ • g
  let v := r⁻¹ • (Q *ᵥ g)
  let e := c' - (c - t • v)
  have ev : Q *ᵥ u = v := mulVec_smul _ _ _
  have hu : form Q u ≤ 1 := by
    have hu' : form Q u = form Q g / r^2 := by
      rw [form,ev]
      unfold u v form
      rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,div_eq_mul_inv,← inv_pow]
      ring
    rw [hu']
    exact (div_le_one (sq_pos_of_pos hr)).mpr hru
  have hg : 1/4 ≤ form Q g / r^2 :=
    (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by linarith)
  have non (z : I → ℝ) : 0 ≤ form Q z :=
    (mul_nonneg hm.le (len_nn z)).trans (lo z)
  have bv (z : I → ℝ) : (z ⬝ᵥ v)^2 ≤ form Q z := by
    have h1 := (non _).trans (projected_form hQ z u hu)
    rw [ev] at h1
    exact sub_nonneg.mp h1
  have er (z : I → ℝ) : (z ⬝ᵥ e)^2 ≤ t^4 * form Q z := by
    have b := (dot_error_bound z e h gridc).trans
      (mul_le_mul_of_nonneg_right hh2 (len_nn z))
    rw [mul_assoc] at b
    exact b.trans (mul_le_mul_of_nonneg_left (lo z) (by positivity))
  have sandwich (z : I → ℝ) :
      (1+15*t^2)*form Q z - t*(z ⬝ᵥ v)^2 ≤ form Q' z ∧
      form Q' z ≤ (1+17*t^2)*form Q z - t*(z ⬝ᵥ v)^2 := by
    have b := (form_error_bound Q' (shape Q v (1+16*t^2) t) h hh gridQ z).trans
      (mul_le_mul_of_nonneg_right hh1 (len_nn z))
    rw [mul_assoc (t^2),form_shape] at b
    have hh' := abs_le.mp (b.trans (mul_le_mul_of_nonneg_left (lo z) (sq_nonneg _)))
    constructor <;> linarith only [hh'.1,hh'.2]
  have low (z : I → ℝ) : m/2*lengthSq z ≤ form Q' z := by
    apply le_trans _ (sandwich z).1
    have h2 : t*(z ⬝ᵥ v)^2 ≤ 1/2 * form Q z := mul_le_mul
      (by linarith) (bv z) (sq_nonneg _) (by norm_num)
    linarith only [h2,lo z,mul_nonneg (sq_nonneg t) (non z)]
  refine ⟨low,?_,?_,?_,?_⟩
  · intro z
    apply le_trans (sandwich z).2
    have b : 1+17*t^2 ≤ 2 := by nlinarith
    linarith only [up z,mul_nonneg ht.le (sq_nonneg (z ⬝ᵥ v)),mul_le_mul_of_nonneg_right b (non z)]
  · have pd := pd_of_lower hQ' (by positivity : 0 < m/2) low
    refine le_trans (det_order pd (shape_symm hQ v (1+17*t^2) t) ?_)
      (shape_contract Q (pd_of_lower hQ hm lo) g r t hg ht hn ht')
    intro z
    rw [form_shape]
    exact (sandwich z).2
  · intro x hx hcut z
    have ucut : u ⬝ᵥ (x-c) ≤ 0 := by
      unfold u
      rw [smul_dotProduct,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hcut
    have hhalf : t ≤ 1/4 := by linarith
    have hh' := support_change hQ x c u z hu hx ucut
    simp only [ev] at hh'
    have hi := center_ideal _ _ _ t ht hhalf (hx z) (bv z) hh'.2
    have hb := center_error _ _ _ _ _ ht hhalf (non z) hi (er z)
    rw [show x - c' = (x-c) + t • v - e by unfold e;abel,
      dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul]
    exact hb.trans (sandwich z).1
  · intro z
    rw [show c' - c = e - t • v by unfold e;abel,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    have t2 : t^2 ≤ 1 := by nlinarith
    have t4 : t^4 ≤ 1 := by nlinarith [sq_nonneg t]
    have eq1 := (er z).trans (mul_le_mul_of_nonneg_right t4 (non z))
    have eq2 := mul_le_mul t2 (bv z) (sq_nonneg _) zero_le_one
    linarith only [eq1,eq2,up z,sq_nonneg (z ⬝ᵥ e + t*(z ⬝ᵥ v))]

omit [DecidableEq I] in
/-- A small affine copy of the cube about an arbitrary competitor has nonzero
width in every direction, even when the competitor lies on the boundary. -/
theorem cube_lower (Q : Matrix I I ℝ) (c y : I → ℝ) (ρ : ℝ)
    (h : ∀ u : I → ℝ, Box u → inside Q c (fun i => (1-ρ)*y i+ρ*u i)) (z : I → ℝ) :
    (ρ^2/4) * lengthSq z ≤ form Q z := by
  let u := fun i => if 0 ≤ z i then (1 : ℝ) else 0
  let v := fun i => if 0 ≤ z i then (0 : ℝ) else 1
  let w := fun a : I → ℝ => (fun i => (1-ρ)*y i+ρ*a i) - c
  have hu : Box u := by intro i; unfold u; split <;> norm_num
  have hv : Box v := by intro i; unfold v; split <;> norm_num
  have e : z ⬝ᵥ w u - z ⬝ᵥ w v = ρ * ∑ i, |z i| := by
    rw [dotProduct,dotProduct,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [w,u,v,Pi.sub_apply]
    split_ifs with hz
    · rw [abs_of_nonneg hz];ring
    · rw [abs_of_neg (lt_of_not_ge hz)];ring
  have sumle : lengthSq z ≤ (∑ i, |z i|)^2 := by
    rw [len_sum,sq,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    exact (show z i ^ 2 = |z i| * |z i| by rw [← sq,sq_abs]).trans_le
      (single_le_sum (f := fun j => |z i| * |z j|) (fun _ _ => by positivity) (mem_univ i))
  have g : (z ⬝ᵥ w u - z ⬝ᵥ w v)^2 ≤ 4 * form Q z := by
    have a : (z ⬝ᵥ w u)^2 ≤ form Q z := h u hu z
    have b : (z ⬝ᵥ w v)^2 ≤ form Q z := h v hv z
    linarith only [a,b,sq_nonneg (z ⬝ᵥ w u + z ⬝ᵥ w v)]
  rw [e,mul_pow] at g
  linarith only [g,mul_le_mul_of_nonneg_left sumle (sq_nonneg ρ)]

end Atlas.Discrepancy.Ellipsoid
