import Atlas.SolverStep

/-! Rational primitives for ellipsoid optimization. State is materialized
in finite tables between iterations, to avoid reevaluation of older states. -/
namespace Atlas.Discrepancy.Ellipsoid
open Finset Matrix Real
open scoped Matrix
variable {I : Type*} [Fintype I] [LinearOrder I]

@[noinline] def prepareTable {α : Type*} [Zero α] (f : I → α) :=
  let entries := (univ.sort (α := I) (· ≤ ·)).map (fun i => (i,f i))
  ((fun i => (entries.lookup i).getD 0), ())

scoped notation:max "table " f:arg => Prod.fst (prepareTable f)

theorem table_eq {α : Type*} [Zero α] (f : I → α) : table f = f := by
  funext i
  have aux (l : List I) (h : i ∈ l) :
      List.lookup i (l.map fun j => (j, f j)) = some (f i) := by
    induction l with
    | nil => simp at h
    | cons j l ih =>
      by_cases e : i = j
      · simp [e]
      simp only [List.map_cons,List.lookup_cons,show (i == j) = false by simp [e]]
      exact ih ((List.mem_cons.mp h).resolve_left e)
  unfold prepareTable
  simp only [aux _ ((mem_sort _).mpr (mem_univ i)),Option.getD_some]

def prepareMatrix (f : I → I → ℚ) : Matrix I I ℚ × Unit :=
  let entries := table (fun i => (table (f i), (0:ℕ)))
  (of (fun i => (entries i).1), ())

scoped notation:max "tabMatrix " f:arg => Prod.fst (prepareMatrix f)

theorem tabMatrix_apply (f : I → I → ℚ) (i j : I) : tabMatrix f i j = f i j := by
  simp only [prepareMatrix,table_eq,of_apply]

def approxRoot (x : ℚ) :=
  ((Nat.sqrt (x.num.natAbs * x.den) + 1 : ℕ) : ℚ) / (x.den : ℚ)

theorem root_integer (N : ℕ) (h : 0 < N) :
    N ≤ (Nat.sqrt N + 1)^2 ∧ (Nat.sqrt N + 1)^2 ≤ 4*N := by
  have h1 := Nat.sqrt_le N
  have h2 := Nat.lt_succ_sqrt N
  rcases Nat.eq_zero_or_pos (Nat.sqrt N) with e|e
  · simp [e] at h2
    omega
  · change N < (Nat.sqrt N + 1)*(Nat.sqrt N + 1) at h2
    constructor
    · simpa [sq] using h2.le
    nlinarith

theorem root_bound (x : ℚ) (hx : 0 < (x:ℝ)) :
    0 < (approxRoot x : ℝ) ∧ (approxRoot x : ℝ)^2 ≤ 4*(x:ℝ) ∧
    (x:ℝ) ≤ (approxRoot x : ℝ)^2 := by
  have hq : 0 < x := by exact_mod_cast hx
  have hn := Rat.num_pos.mpr hq
  have hp : 0 < x.num.natAbs := Int.natAbs_pos.mpr hn.ne'
  have hd := x.den_pos
  let N := x.num.natAbs * x.den
  obtain ⟨hl,hu⟩ := root_integer N (Nat.mul_pos hp hd)
  have h1 : (N:ℝ) ≤ ((Nat.sqrt N + 1 : ℕ) : ℝ)^2 := by exact_mod_cast hl
  have h2 : ((Nat.sqrt N + 1 : ℕ) : ℝ)^2 ≤ 4*(N:ℝ) := by exact_mod_cast hu
  have hd' : 0 < (x.den:ℝ) := by positivity
  have hn' : (N:ℝ) = (x.num:ℝ)*x.den := by
    rw [show N = _ from rfl,Nat.cast_mul,Int.cast_natAbs,abs_of_nonneg hn.le]
  rw [hn'] at h1 h2
  unfold approxRoot
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  refine ⟨by positivity,?_⟩
  rw [Rat.cast_def x]
  change (((Nat.sqrt N+1:ℕ):ℝ) / x.den)^2 ≤ 4 * _ ∧ _ ≤ (((Nat.sqrt N+1:ℕ):ℝ) / x.den)^2
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hd'), le_div_iff₀ (sq_pos_of_pos hd')]
  have ndiv : (x.num:ℝ) / x.den * x.den ^ 2 = x.num * (x.den:ℝ) := by field_simp;ring
  rw [mul_assoc (4:ℝ),ndiv]
  exact ⟨h2,h1⟩

def snap (h y : ℚ) := (⌊y/h⌋ : ℤ) * h

theorem snap_bound (h y : ℚ) (hh : 0 < (h:ℝ)) :
    |(snap h y : ℝ) - (y:ℝ)| ≤ h := by
  have hp : 0 < h := by exact_mod_cast hh
  have lo := (le_div_iff₀ hp).mp (Int.floor_le (y/h))
  have hi := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (y/h))
  have e : |snap h y - y| ≤ h := by
    unfold snap
    rw [abs_le]
    constructor <;> linarith
  exact_mod_cast e

structure State (I : Type*) where
  center : I → ℚ
  matrix : Matrix I I ℚ

def delta (n : ℕ) : ℚ := 1/(256*(n:ℚ))

def grid (n T : ℕ) : ℚ := (delta n)^2 / (n * 2^T : ℚ)

def initial (I : Type*) [Fintype I] [LinearOrder I] : State I :=
  ⟨fun _ => 0, (Fintype.card I : ℚ) • (1 : Matrix I I ℚ)⟩

def advanceGrid (T : ℕ) (s : State I) (g : I → ℚ) : State I :=
  let n := Fintype.card I
  let t := delta n
  let h := grid n T
  let w := table (s.matrix *ᵥ g)
  let r := approxRoot (g ⬝ᵥ w)
  let v := table (r⁻¹ • w)
  ⟨table (fun i => snap h (s.center i - t * v i)),
    tabMatrix (fun i j => snap h ((1+16*t^2)*s.matrix i j - t*(v i * v j)))⟩

noncomputable section
def liftV (x : I → ℚ) := fun i => (x i : ℝ)
def liftM (Q : Matrix I I ℚ) := Q.map (fun q => (q : ℝ))

omit [LinearOrder I] in
theorem lift_form (Q : Matrix I I ℚ) (g : I → ℚ) :
    ((g ⬝ᵥ Q *ᵥ g : ℚ) : ℝ) = form (liftM Q) (liftV g) := by
  simp only [form,mulVec,dotProduct,Rat.cast_sum,Rat.cast_mul,liftM,liftV,map_apply]

omit [LinearOrder I] in
theorem lift_action (Q : Matrix I I ℚ) (g : I → ℚ) (i : I) :
    (((Q *ᵥ g) i : ℚ) : ℝ) = (liftM Q *ᵥ liftV g) i := by
  simp only [mulVec,dotProduct,Rat.cast_sum,Rat.cast_mul,liftM,liftV,map_apply]

theorem advance_symmetric (T : ℕ) (s : State I) (g : I → ℚ)
    (hs : (liftM s.matrix).IsHermitian) :
    (liftM (advanceGrid T s g).matrix).IsHermitian := by
  unfold IsHermitian
  ext i j
  have e : s.matrix j i = s.matrix i j := by
    have hh := hs.apply i j
    simpa [liftM] using hh
  simp only [liftM,advanceGrid,tabMatrix_apply,map_apply,conjTranspose_apply,star_trivial,e]
  rw [mul_comm (table _ j) (table _ i)]

theorem delta_props {n : ℕ} (hn : 0 < n) :
    0 < (delta n:ℝ) ∧ (delta n:ℝ) ≤ 1/256 ∧ (delta n:ℝ) * n = 1/256 := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [delta,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one]
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith),?_⟩
  field_simp;ring

theorem grid_props {n T k : ℕ} (hn : 0 < n) (hk : k ≤ T) :
    0 < (grid n T : ℝ) ∧
    (n:ℝ)*(grid n T : ℝ) ≤ (delta n:ℝ)^2 * (1/2^k) ∧
    (n:ℝ)*(grid n T : ℝ)^2 ≤ (delta n:ℝ)^4 * (1/2^k) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (2:ℝ)^k ≤ 2^T := pow_le_pow_right₀ (by norm_num) hk
  have h3 : (1:ℝ) ≤ 2^T := one_le_pow₀ (by norm_num)
  have hp := (delta_props hn).1
  simp only [grid,Rat.cast_div,Rat.cast_pow,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat]
  refine ⟨by positivity,?_,?_⟩
  · rw [← div_div,← mul_div_assoc, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0), mul_one_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h2
  · have hb : (2:ℝ)^k ≤ n * (2^T)^2 :=
      h2.trans ((by nlinarith : (2:ℝ)^T ≤ (2^T)^2).trans (le_mul_of_one_le_left (by positivity) h1))
    have e : (n:ℝ) * ((delta n:ℝ)^2 / (n * 2^T : ℝ))^2 =
        (delta n:ℝ)^4 / (n * (2^T)^2 : ℝ) := by field_simp;ring
    rw [e,mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hb

def invariant (s : State I) (k : ℕ) : Prop :=
  (liftM s.matrix).IsHermitian ∧
  (∀ z, (1/(2:ℝ)^k)*lengthSq z ≤ form (liftM s.matrix) z) ∧
  (∀ z, form (liftM s.matrix) z ≤ ((Fintype.card I:ℝ)*2^k)*lengthSq z)

theorem advance_spec [Nonempty I] (T k : ℕ) (hk : k ≤ T) (s : State I) (g : I → ℚ)
    (hg : liftV g ≠ 0) (hs : invariant s k) :
    let u := advanceGrid T s g
    invariant u (k+1) ∧
    (liftM u.matrix).det ≤ exp (-(delta (Fintype.card I):ℝ)/32) * (liftM s.matrix).det ∧
    (∀ x, inside (liftM s.matrix) (liftV s.center) x → liftV g ⬝ᵥ (x-liftV s.center) ≤ 0 →
      inside (liftM u.matrix) (liftV u.center) x) ∧
    (∀ z, (z ⬝ᵥ (liftV u.center - liftV s.center))^2 ≤
      4*((Fintype.card I:ℝ)*2^k)*lengthSq z) := by
  intro u
  let n := Fintype.card I
  let t := delta n
  let h := grid n T
  let r := approxRoot (g ⬝ᵥ s.matrix *ᵥ g)
  have hp : 0 < (↑(g ⬝ᵥ s.matrix *ᵥ g) : ℝ) := by
    rw [lift_form]
    exact (mul_pos (by positivity) (len_pos hg)).trans_le (hs.2.1 _)
  obtain ⟨hr,hrl,hru⟩ := root_bound _ hp
  rw [lift_form] at hrl hru
  obtain ⟨ht,ht',hn⟩ := delta_props (Fintype.card_pos (α := I))
  obtain ⟨hh,h1,h2⟩ := grid_props (Fintype.card_pos (α := I)) hk
  have hu := advance_symmetric T s g hs.1
  have q : ∀ i j, |liftM u.matrix i j - shape (liftM s.matrix)
      ((r:ℝ)⁻¹ • (liftM s.matrix *ᵥ liftV g)) (1+16*(t:ℝ)^2) t i j| ≤ h := by
    intro i j
    simp only [u,advanceGrid,table_eq,tabMatrix_apply,liftM,map_apply]
    have e := snap_bound h ((1+16*t^2)*s.matrix i j -
      t*((r⁻¹*(s.matrix *ᵥ g) i)*(r⁻¹*(s.matrix *ᵥ g) j))) hh
    simpa only [shape,Matrix.sub_apply,smul_apply,smul_eq_mul,vecMulVec_apply,
      Pi.smul_apply,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,
      Rat.cast_pow,Rat.cast_inv,lift_action,liftM,map_apply] using e
  have a : ∀ i, |liftV u.center i - (liftV s.center i -
      (t:ℝ)*((r:ℝ)⁻¹*(liftM s.matrix *ᵥ liftV g) i))| ≤ h := by
    intro i
    simp only [u,advanceGrid,table_eq,liftV]
    simpa only [Pi.smul_apply,smul_eq_mul,Rat.cast_sub,Rat.cast_mul,Rat.cast_inv,lift_action,liftV]
      using snap_bound h (s.center i - t*(r⁻¹*(s.matrix *ᵥ g) i)) hh
  obtain ⟨low,up,de,inside',move⟩ := certify_step _ _ _ _ _ _ _ _ _ _ ht ht' hn hr hrl hru
    (by positivity) hs.1 hs.2.1 hs.2.2 hh.le h1 h2 hu q a
  refine ⟨⟨hu,?_,?_⟩,de,inside',move⟩
  · intro z
    rw [pow_succ,← div_div]
    exact low z
  · intro z
    rw [pow_succ,mul_comm ((2:ℝ)^k),← mul_assoc,mul_comm _ (2:ℝ),mul_assoc 2]
    exact up z

end
end Atlas.Discrepancy.Ellipsoid
