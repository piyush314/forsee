import Atlas.WalkNet
import Mathlib.Analysis.Calculus.MeanValue

/-!
# An exponential potential for the Gram–Schmidt walk

The pivot coefficient in a fixed dual direction is a. When the other active
span shrinks, a changes to a+b. The centered two-point cumulant carries the
pivot between updates. Its change is absorbed by the gain in squared residual
length and the loss of squared projection of the dual direction.
-/
noncomputable section
namespace Atlas.Discrepancy.Walk
open Real Set
open scoped RealInnerProductSpace

def partition (x a : ℝ) := (1+x)/2 * exp a + (1-x)/2 * exp (-a)
def signedPart (x a : ℝ) := (1+x)/2 * exp a - (1-x)/2 * exp (-a)
def tilt (x a : ℝ) := signedPart x a / partition x a
def cumulant (x a : ℝ) := log (partition x a) - x*a

theorem partition_pos {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (a : ℝ) : 0 < partition x a := by
  unfold partition
  rcases hx.2.eq_or_lt with e|h
  · rw [e]; norm_num; positivity
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (by linarith [hx.1]) (exp_pos _).le) (mul_pos (by linarith) (exp_pos _))

theorem signed_abs {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (a : ℝ) :
    |signedPart x a| ≤ partition x a := by
  have p := mul_nonneg (show 0 ≤ (1+x)/2 by linarith [hx.1]) (exp_pos a).le
  have q := mul_nonneg (show 0 ≤ (1-x)/2 by linarith [hx.2]) (exp_pos (-a)).le
  unfold signedPart partition
  rw [abs_le]; constructor <;> linarith

theorem partition_deriv (x a : ℝ) : HasDerivAt (partition x) (signedPart x a) a := by
  have h := hasDerivAt_id' a
  simpa [partition,signedPart,sub_eq_add_neg] using
    (h.exp.const_mul ((1+x)/2)).add (h.neg.exp.const_mul ((1-x)/2))

theorem signed_deriv (x a : ℝ) : HasDerivAt (signedPart x) (partition x a) a := by
  have h := hasDerivAt_id' a
  simpa [partition,signedPart] using
    (h.exp.const_mul ((1+x)/2)).sub (h.neg.exp.const_mul ((1-x)/2))

theorem tilt_deriv {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (a : ℝ) :
    HasDerivAt (tilt x) (1 - tilt x a ^ 2) a := by
  have hp := partition_pos hx a
  convert (signed_deriv x a).div (partition_deriv x a) hp.ne' using 1
  unfold tilt
  field_simp
  ring

theorem tilt_change {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (a : ℝ) :
    |tilt x a - x| ≤ |a| := by
  have bd (t : ℝ) (_ : t ∈ (Set.univ : Set ℝ)) : ‖1 - tilt x t ^ 2‖ ≤ (1:ℝ) := by
    have hm : |tilt x t| ≤ 1 := by
      unfold tilt
      rw [abs_div,abs_of_pos (partition_pos hx _)]
      exact (div_le_one (partition_pos hx _)).mpr (signed_abs hx _)
    rw [Real.norm_eq_abs,abs_le]
    have hs := sq_le_sq.mpr (hm.trans (le_abs_self _))
    constructor <;> nlinarith [sq_nonneg (tilt x t)]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (tilt_deriv hx t).hasDerivWithinAt) bd convex_univ (mem_univ 0) (mem_univ a)
  have hz : tilt x 0 = x := by
    unfold tilt signedPart partition
    simp only [neg_zero,exp_zero,mul_one]
    rw [show (1+x)/2+(1-x)/2 = 1 by ring]; ring
  simpa [hz] using h

theorem cumulant_deriv {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (a : ℝ) :
    HasDerivAt (cumulant x) (tilt x a - x) a := by
  simpa [cumulant, tilt] using
    ((partition_deriv x a).log (partition_pos hx a).ne').sub ((hasDerivAt_id' a).const_mul x)

theorem cumulant_change {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (a b : ℝ) :
    cumulant x (a+b) ≤ cumulant x a + |a| * |b| + b^2 := by
  let M := |a| + |b|
  have bd (t : ℝ) (ht : t ∈ Icc (-M) M) : ‖tilt x t - x‖ ≤ M :=
    (Real.norm_eq_abs _).trans_le ((tilt_change hx t).trans (abs_le.mpr ht))
  have ha : a ∈ Icc (-M) M := abs_le.mp (le_add_of_nonneg_right (abs_nonneg _))
  have hb : a+b ∈ Icc (-M) M := abs_le.mp (abs_add_le _ _)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (cumulant_deriv hx t).hasDerivWithinAt) bd (convex_Icc _ _) ha hb
  rw [Real.norm_eq_abs,Real.norm_eq_abs,add_sub_cancel_left] at h
  unfold M at h
  nlinarith [le_abs_self (cumulant x (a+b) - cumulant x a),sq_abs b]

theorem cumulant_sq {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (a : ℝ) : cumulant x a ≤ a^2 := by
  have hz : cumulant x 0 = 0 := by
    unfold cumulant partition
    simp only [neg_zero,exp_zero,mul_one,mul_zero,sub_zero]
    rw [show (1+x)/2+(1-x)/2 = 1 by ring,log_one]
  simpa [hz] using cumulant_change hx 0 a

theorem cumulant_fixed {x : ℝ} (hx : x = -1 ∨ x = 1) (a : ℝ) : cumulant x a = 0 := by
  rcases hx with rfl|rfl <;> norm_num [cumulant,partition,Real.log_exp]

/-- Averaging a centered update of the pivot incurs no change in its
two-point potential if the pivot residual is held fixed. -/
theorem cumulant_split (x y z a p t : ℝ) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) (hz : z ∈ Icc (-1:ℝ) 1) (h : p*y + (1-p)*z = x) :
    p * exp ((y-x)*a + (cumulant y a + t)) +
    (1-p) * exp ((z-x)*a + (cumulant z a + t)) = exp (cumulant x a + t) := by
  have e (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) :
      exp ((u-x)*a + (cumulant u a + t)) = partition u a * exp (t-x*a) := by
    rw [show (u-x)*a + (cumulant u a + t) = log (partition u a) + (t-x*a) by unfold cumulant;ring,
      exp_add,exp_log (partition_pos hu a)]
  have ex := e x hx
  rw [sub_self,zero_mul,zero_add] at ex
  rw [e y hy,e z hz,ex]
  simp only [← mul_assoc,← add_mul]
  congr 1
  unfold partition
  linear_combination (exp a / 2 - exp (-a) / 2) * h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def proj (S : Submodule ℝ E) (v : E) : E := (S.orthogonalProjection v : E)
def res (S : Submodule ℝ E) (v : E) : E := v - proj S v

theorem proj_in (S : Submodule ℝ E) (v : E) : proj S v ∈ S := (S.orthogonalProjection v).property

theorem res_orth (S : Submodule ℝ E) (v w : E) (hw : w ∈ S) : ⟪res S v,w⟫ = 0 :=
  Submodule.orthogonalProjection_inner_eq_zero v w hw

theorem proj_pair (S : Submodule ℝ E) (v w : E) (hw : w ∈ S) : ⟪proj S v,w⟫ = ⟪v,w⟫ := by
  have h := res_orth S v w hw
  rw [res,inner_sub_left,sub_eq_zero] at h
  exact h.symm

theorem res_norm (S : Submodule ℝ E) (v : E) : ‖res S v‖^2 = ‖v‖^2 - ‖proj S v‖^2 := by
  rw [res,norm_sub_sq_real,← proj_pair S v _ (proj_in S v),real_inner_self_eq_norm_sq]
  ring

theorem proj_gap {T S : Submodule ℝ E} (h : T ≤ S) (v : E) :
    ‖proj S v - proj T v‖^2 = ‖proj S v‖^2 - ‖proj T v‖^2 := by
  rw [norm_sub_sq_real,proj_pair S v _ (h (proj_in T v)),
    ← proj_pair T v _ (proj_in T v),real_inner_self_eq_norm_sq]
  ring

theorem projection_le {T S : Submodule ℝ E} (h : T ≤ S) (v : E) :
    ‖proj T v‖^2 ≤ ‖proj S v‖^2 := sub_nonneg.mp ((proj_gap h v) ▸ sq_nonneg _)

theorem proj_difference_pair {T S : Submodule ℝ E} (h : T ≤ S) (v d : E) :
    ⟪d,res T v⟫ = ⟪d,res S v⟫ + ⟪proj S d - proj T d,proj S v - proj T v⟫ := by
  have hz : ⟪proj T d,proj S v⟫ = ⟪proj T d,proj T v⟫ := by
    rw [real_inner_comm,proj_pair S _ _ (h (proj_in T d)),
      ← proj_pair T v _ (proj_in T d)];exact real_inner_comm _ _
  rw [inner_sub_left,inner_sub_right,inner_sub_right,hz,sub_self,sub_zero,
    proj_pair S d _ (proj_in S v),proj_pair S d _ (h (proj_in T v))]
  unfold res
  simp only [inner_sub_right]
  ring

/-- An active pivot v, the span S of all *other* active vectors, and a fixed
direction d, which incorporates the MGF parameter. -/
def reserve (S : Submodule ℝ E) (v d : E) :=
  (1-‖res S v‖^2) * ⟪d,res S v⟫^2 + 20*‖proj S d‖^2

def budget (S : Submodule ℝ E) (v d : E) (x : ℝ) :=
  cumulant x ⟪d,res S v⟫ + reserve S v d

theorem pivot_bound {T S : Submodule ℝ E} (h : T ≤ S) (v d : E) (hv : ‖v‖^2 ≤ 1)
    (hs : v ∈ S) (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    budget T v d x ≤ 20*‖proj S d‖^2 := by
  have hp : res T v ∈ S := S.sub_mem hs (h (proj_in T v))
  have hnorm : ‖res T v‖^2 ≤ 1 := by rw [res_norm]; linarith [sq_nonneg (‖proj T v‖)]
  have hp' : ⟪proj T d,res T v⟫ = 0 := by
    rw [real_inner_comm];exact res_orth T v _ (proj_in T d)
  have hinner : ⟪proj S d-proj T d,res T v⟫ = ⟪d,res T v⟫ := by
    rw [inner_sub_left,hp',sub_zero,proj_pair S d _ hp]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (proj S d-proj T d) (res T v)) 2
  rw [sq_abs,hinner,mul_pow] at hh
  have hr := hh.trans (mul_le_of_le_one_right (sq_nonneg _) hnorm)
  rw [proj_gap h] at hr
  unfold budget reserve
  nlinarith only [cumulant_sq hx ⟪d,res T v⟫,hr,sq_nonneg (⟪d,res T v⟫),
    mul_nonneg (sq_nonneg ‖res T v‖) (sq_nonneg ⟪d,res T v⟫)]

theorem pivot_release (S : Submodule ℝ E) (v d : E) (hv : ‖v‖^2 ≤ 1)
    (x : ℝ) (hx : x = -1 ∨ x = 1) :
    20*‖proj S d‖^2 ≤ budget S v d x := by
  have hnorm : ‖res S v‖^2 ≤ 1 := by rw [res_norm]; linarith [sq_nonneg (‖proj S v‖)]
  rw [budget,cumulant_fixed hx,zero_add,reserve]
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hnorm) (sq_nonneg _))

theorem pivot_shrink {T S : Submodule ℝ E} (h : T ≤ S) (v d : E) (hv : ‖v‖^2 ≤ 1)
    (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    budget T v d x ≤ budget S v d x := by
  let a := ⟪d,res S v⟫
  let u := proj S d - proj T d
  let z := proj S v - proj T v
  let b := ⟪u,z⟫
  have hb : ⟪d,res T v⟫ = a+b := proj_difference_pair h v d
  have hr : ‖res T v‖^2 = ‖res S v‖^2 + ‖z‖^2 := by
    unfold z
    rw [res_norm,res_norm,proj_gap h]; ring
  have hD : ‖proj S d‖^2 = ‖proj T d‖^2 + ‖u‖^2 := by
    unfold u
    rw [proj_gap h];ring
  have hnorm : ‖res T v‖^2 ≤ 1 := by rw [res_norm]; linarith [sq_nonneg (‖proj T v‖)]
  have hZ : ‖z‖^2 ≤ 1 := by linarith [sq_nonneg ‖res S v‖]
  have hbs : b^2 ≤ ‖u‖^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u z) 2
    rw [sq_abs,mul_pow] at hh
    exact hh.trans (mul_le_of_le_one_right (sq_nonneg _) hZ)
  have hmix : 3 * (|a| * |b|) ≤ ‖z‖^2 * a^2 + 3 * ‖u‖^2 := by
    have h1 := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u z) (abs_nonneg a)
    change |a| * |b| ≤ _ at h1
    have h2 := sq_nonneg (2 * ‖z‖ * |a| - 3 * ‖u‖)
    rw [sub_sq,mul_pow,mul_pow,sq_abs] at h2
    nlinarith only [h1,h2,sq_nonneg ‖u‖]
  have hinc : (1-‖res T v‖^2) * (a+b)^2 ≤
      (1-‖res T v‖^2) * a^2 + 2*(|a| * |b|) + b^2 := by
    have he : a*b ≤ |a| * |b| := by rw [← abs_mul];exact le_abs_self _
    have h1 : (a+b)^2 ≤ a^2 + (2*(|a| * |b|) + b^2) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hnorm)
    nlinarith only [h2,mul_nonneg (sq_nonneg ‖res T v‖)
      (show 0 ≤ 2*(|a| * |b|)+b^2 by positivity)]
  unfold budget reserve
  rw [hb,hD]
  change _ ≤ cumulant x a + ((1-‖res S v‖^2) * a^2 + _)
  linarith only [hinc,hmix,hbs,cumulant_change hx a b,congrArg (fun t : ℝ => t*a^2) hr,
    sq_nonneg ‖u‖]
end Atlas.Discrepancy.Walk
