import Atlas.FoldLP

/-! A passing identity test is a global certificate over all positive
real diagonal folds. This proof uses supporting planes of the exponential
at active peaks. No discretization of the competing fold is needed. -/
noncomputable section
namespace Atlas.Preconditioning.Fold
open Finset Real
variable {m n k : ℕ}

def price (t : Term k) (d : Fin (k+1) → ℝ) :=
  (t.coeff:ℝ) * t.a.weight * t.b.weight + (t.mass:ℝ) * t.diff d

theorem support (a b : Face k) (c : ℚ) (hc : 0 ≤ c) (ha : 0 ≤ a.weight) (hb : 0 ≤ b.weight)
    (d : Fin (k+1) → ℝ) (x y : ℝ)
    (hx : ∀ i ∈ a.keys, (a.weight:ℝ)*exp (2*d i) ≤ x)
    (hy : ∀ j ∈ b.keys, (b.weight:ℝ)*exp (-2*d j) ≤ y) :
    price ⟨c,a,b⟩ d ≤ c*x*y := by
  obtain ⟨i,hi,ei⟩ := exists_mem_eq_sup' a.active d
  obtain ⟨j,hj,ej⟩ := exists_mem_eq_inf' b.active d
  have p := hx i hi
  have q := hy j hj
  have px : 0 ≤ x := le_trans (by positivity) p
  have h := mul_le_mul (mul_le_mul_of_nonneg_left p (Rat.cast_nonneg.mpr hc)) q
    (by positivity) (by positivity)
  refine le_trans ?_ h
  have h' := mul_le_mul_of_nonneg_left (add_one_le_exp (2*d i + -2*d j))
    (by positivity : 0 ≤ (c:ℝ)*a.weight*b.weight)
  rw [exp_add] at h'
  simp only [price,Term.mass,Term.diff,ei,ej,Rat.cast_mul,Rat.cast_ofNat]
  linarith only [h']

def pull (x : Fin (k+1) → ℚ) (d : Fin (k+1) → ℝ) :=
  fun i => (x i:ℝ) * exp (d i)

theorem peak_input (x : Fin (k+1) → ℚ) (d : Fin (k+1) → ℝ) :
    0 ≤ (peakFace x).weight ∧
    ∀ i ∈ (peakFace x).keys, ((peakFace x).weight:ℝ) * exp (2*d i) ≤ peak (pull x d) := by
  refine ⟨le_sup'_of_le (fun j => x j ^ 2) (mem_univ 0) (sq_nonneg _),?_⟩
  intro i hi
  apply le_trans _ (le_sup' (fun j => pull x d j ^ 2) (mem_univ i))
  change (↑(peak x):ℝ) * exp (2*d i) ≤ _
  rw [← (mem_filter.mp hi).2,Rat.cast_pow,pull,mul_pow,two_mul,exp_add,sq]
  apply le_of_eq;ring
  
theorem power_input (x : Fin (k+1) → ℚ) (d : Fin (k+1) → ℝ) (l : Fin (k+1)) :
    0 ≤ (powerFace x l).weight ∧
    ∀ i ∈ (powerFace x l).keys, ((powerFace x l).weight:ℝ)*exp (2*d i) ≤ pull x d l ^ 2 := by
  refine ⟨sq_nonneg _,?_⟩
  intro i hi
  obtain rfl := mem_singleton.mp hi
  simp [powerFace,pull,mul_pow,two_mul,exp_add,sq]
  apply le_of_eq;ring

theorem against (x y : Fin (k+1) → ℚ) (d : Fin (k+1) → ℝ)
    (c e : ℚ) (hc : 0 ≤ c) (he : 0 ≤ e) :
    price ⟨e,peakFace x,peakFace y⟩ d +
      (∑ l, (price ⟨c,peakFace x,powerFace y l⟩ d + price ⟨c,powerFace x l,peakFace y⟩ d)) ≤
    e * peak (pull x d) * peak (pull y (-d)) +
      ∑ l, ((c:ℝ)*peak (pull x d)*pull y (-d) l^2 + (c:ℝ)*pull x d l^2*peak (pull y (-d))) := by
  obtain ⟨ax,px⟩ := peak_input x d
  obtain ⟨ay,py⟩ := peak_input y (-d)
  simp only [Pi.neg_apply,mul_neg,← neg_mul] at py
  refine add_le_add (support _ _ _ he ax ay d _ _ px py) (sum_le_sum fun l _ => ?_)
  obtain ⟨ax',px'⟩ := power_input x d l
  obtain ⟨ay',py'⟩ := power_input y (-d) l
  simp only [Pi.neg_apply,mul_neg,← neg_mul] at py'
  exact add_le_add (support _ _ _ hc ax ay' d _ _ px py') (support _ _ _ hc ax' ay d _ _ px' py)

theorem expandLists {α : Type*} (f : Fin n → List α) (q : α → ℝ) :
    (((List.finRange n).flatMap f).map q).sum = ∑ i, ((f i).map q).sum := by
  have aux (l : List (Fin n)) :
      ((l.flatMap f).map q).sum = (l.map fun i => ((f i).map q).sum).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,
        List.map_cons,List.sum_cons]
  rw [aux,← List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange]

def aggregate (X : Fin m → Fin (k+1) → ℝ) (Y : Fin n → Fin (k+1) → ℝ) (c e : ℝ) :=
  ∑ i, ∑ j, (e * peak (X i) * peak (Y j) +
      ∑ l, (c * peak (X i) * Y j l^2 + c * X i l^2 * peak (Y j)))

theorem aggregate_eq (X : Fin m → Fin (k+1) → ℝ) (Y : Fin n → Fin (k+1) → ℝ) (c e : ℝ) :
    aggregate X Y c e = c * (ranges X * power Y + ranges Y * power X) + e * (ranges X * ranges Y) := by
  simp only [aggregate,ranges,power,sum_add_distrib,← sum_mul,← mul_sum]
  ring

theorem price_decomposition (A : Rows m k) (B : Rows n k) (c e : ℚ) (d : Fin (k+1) → ℝ) :
    ((terms A B c e).map fun t => price t d).sum =
      (↑(objective A B c e (fun _ => 1)):ℝ) + slopeR (terms A B c e) d := by
  unfold price
  rw [List.sum_map_add]
  unfold slopeR
  congr 1
  rw [cast_objective]
  unfold objective scale unscale
  simp only [Rat.cast_one,mul_one,div_one]
  rw [← aggregate_eq]
  simp only [terms,expandLists,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    aggregate,peakFace,powerFace,cast_peak,Rat.cast_pow]

theorem global_support (A : Rows m k) (B : Rows n k) (c e : ℚ) (hc : 0 ≤ c) (he : 0 ≤ e)
    (h : Fin (k+1) → ℝ) (hp : ∀ i, 0 < h i) :
    (↑(objective A B c e (fun _ => 1)):ℝ) + slopeR (terms A B c e) (fun i => log (h i)) ≤
    objective (fun i l => (A i l:ℝ)) (fun j l => (B j l:ℝ)) (c:ℝ) (e:ℝ) h := by
  rw [← price_decomposition]
  let d := fun i => log (h i)
  have bound : ((terms A B c e).map fun t => price t d).sum ≤
      aggregate (fun i => pull (A i) d) (fun j => pull (B j) (-d)) c e := by
    simp only [terms,expandLists,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,aggregate]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => against (A i) (B j) d c e hc he
  rw [aggregate_eq] at bound
  have X : (fun i => pull (A i) d) = scale (fun i l => (A i l:ℝ)) h := by
    funext i l
    simp [pull,scale,d,exp_log (hp _)]
  have Y : (fun i => pull (B i) (-d)) = unscale (fun i l => (B i l:ℝ)) h := by
    funext i l
    simp [pull,unscale,d,exp_neg,exp_log (hp _),div_eq_mul_inv]
  rw [X,Y] at bound
  exact bound

theorem identity_optimal (A : Rows m k) (B : Rows n k) (c e : ℚ) (hc : 0 ≤ c) (he : 0 ≤ e)
    (test : identityTest (terms A B c e) = true) (h : Fin (k+1) → ℝ) (hp : ∀ i, 0 < h i) :
    (↑(objective A B c e (fun _ => 1)):ℝ) ≤
    objective (fun i l => (A i l:ℝ)) (fun j l => (B j l:ℝ)) (c:ℝ) (e:ℝ) h :=
  (le_add_of_nonneg_right ((identityTest_spec _).mp test _)).trans (global_support A B c e hc he h hp)

end Atlas.Preconditioning.Fold
end

namespace Atlas.Preconditioning.Fold
variable {m n k : ℕ}

/-- Skip the grid when the identity is feasible and has a certificate. -/
def screened (g : Grid) (A : Rows m k) (B : Rows n k) (c e : ℚ) :=
  if g.lo ≤ 1 ∧ 1 ≤ g.hi ∧ identityTest (terms A B c e) then fun _ => (1:ℚ)
  else solve g A B c e

theorem screened_feasible (g : Grid) (hv : g.Valid) (A : Rows m k) (B : Rows n k)
    (c e : ℚ) (i : Fin (k+1)) :
    g.lo ≤ screened g A B c e i ∧ screened g A B c e i ≤ g.hi := by
  unfold screened
  split
  · next h => exact ⟨h.1,h.2.1⟩
  exact solve_feasible g hv A B c e i

theorem screened_global (g : Grid) (hv : g.Valid) (A : Rows m k) (B : Rows n k)
    (c e : ℚ) (hc : 0 ≤ c) (he : 0 ≤ e)
    (x : Fin (k+1) → ℝ) (hx : ∀ i, g.lo ≤ x i ∧ x i ≤ g.hi) :
    (↑(objective A B c e (screened g A B c e)) : ℝ) ≤
      (g.ratio:ℝ)^2 * objective (fun i j => (A i j:ℝ)) (fun i j => (B i j:ℝ)) (c:ℝ) (e:ℝ) x := by
  unfold screened
  split
  · next h =>
    apply (identity_optimal A B c e hc he h.2.2 x
      (fun i => (Rat.cast_pos.mpr hv.1).trans_le (hx i).1)).trans
    apply le_mul_of_one_le_left _ (one_le_pow₀ (by exact_mod_cast hv.2.2.1))
    unfold objective
    exact add_nonneg (mul_nonneg (Rat.cast_nonneg.mpr hc) (add_nonneg
      (mul_nonneg (ranges_nn _) (power_nn _)) (mul_nonneg (ranges_nn _) (power_nn _))))
      (mul_nonneg (Rat.cast_nonneg.mpr he) (mul_nonneg (ranges_nn _) (ranges_nn _)))
  exact solve_global g hv A B c e hc he x hx

end Atlas.Preconditioning.Fold
