import Atlas.JacobiSolve

/-! Convergence of spectral projectors, allowing repeated eigenvalues.
The selected ranks must form a union of entire eigenspaces. Individual
signs and bases within a repeated eigenspace need not converge. -/
namespace Atlas.Preconditioning.Fold.Structured
open Finset Matrix Filter Topology
open scoped Matrix
variable {k : ℕ}

/-- A mask on ranks of the descending spectrum. -/
def separatedRanks (e : Fin (k+1) → ℝ) (S : Fin (k+1) → Bool) (γ : ℝ) : Prop :=
  ∀ i j, S i ≠ S j → γ ≤ |e j - e i|

theorem separation_exists (e : Fin (k+1) → ℝ) (S : Fin (k+1) → Bool)
    (h : ∀ i j, e i = e j → S i = S j) : ∃ γ, 0 < γ ∧ separatedRanks e S γ := by
  let d := fun i j => if S i = S j then (1:ℝ) else |e j - e i|
  let row := fun i => univ.inf' univ_nonempty (d i)
  refine ⟨univ.inf' univ_nonempty row,?_,?_⟩
  · simp only [row,lt_inf'_iff,mem_univ,forall_true_left,d]
    intro i j
    split
    · exact zero_lt_one
    next hn =>
    exact abs_pos.mpr (sub_ne_zero.mpr (fun he => hn (h _ _ he.symm)))
  intro i j hn
  have hx : univ.inf' univ_nonempty row ≤ d i j :=
    (inf'_le row (mem_univ i)).trans (inf'_le (d i) (mem_univ j))
  simpa only [d,if_neg hn] using hx

noncomputable def rankProjector (U : SquareR k) (S : Fin (k+1) → Bool) :=
  U * diagonal (fun i => (S i).toNat : Fin (k+1) → ℝ) * Uᵀ

noncomputable def realMass (M : SquareR k) := ∑ i, ∑ j, M i j^2

theorem real_mass_trace (M : SquareR k) : realMass M = trace (M*Mᵀ) := by
  simp only [realMass,Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,sq]

theorem projected_mass (U V : SquareR k) (hu : U*Uᵀ = 1) (hv : V*Vᵀ = 1)
    (S : Fin (k+1) → Bool) :
    let W := Uᵀ*V
    realMass (rankProjector U S - rankProjector V S) =
      ∑ i, ∑ j, (((S i).toNat - (S j).toNat : ℝ) * W i j)^2 := by
  intro W
  let P := diagonal (fun i => (S i).toNat : Fin (k+1) → ℝ)
  let X := rankProjector U S - rankProjector V S
  have e : Uᵀ * X * V = P * W - W * P := by
    unfold X W rankProjector
    rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_eq_one_comm.mp hu,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc Uᵀ,
      Matrix.mul_assoc _ Vᵀ,Matrix.mul_eq_one_comm.mp hv,Matrix.mul_one,
      ← Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ]
  have h1 : realMass (Uᵀ * X * V) = realMass X := by
    rw [real_mass_trace,real_mass_trace,transpose_mul,transpose_mul,transpose_transpose,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ V Vᵀ,hv,Matrix.mul_one,Matrix.mul_assoc _ X,
      ← Matrix.mul_assoc X,← Matrix.mul_assoc,trace_mul_cycle,hu,Matrix.one_mul]
  change realMass X = _
  rw [← h1,e]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

theorem real_entry_unit (R : SquareR k) (h : R * Rᵀ = 1) (i j : Fin (k+1)) :
    |R i j| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one,← axis_norm R h i]
  exact single_le_sum (f := fun l => R i l ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)

theorem overlap_weight (M : SquareQ k) (h : (castR M).IsHermitian)
    (U : Rotation k) (hs : Antitone (compressQ M U).diag)
    (V : SquareR k) (hV : V * Vᵀ = 1) (he : castR M * V = V * diagonal (ranked h))
    (i j : Fin (k+1)) :
    let R := (castR U.mat)ᵀ * V
    ((ranked h j - ranked h i) * R i j)^2 ≤ 4*(offMass (compressQ M U) : ℝ) := by
  intro R
  let Q := castR U.mat
  have hQ : Q*Qᵀ = 1 := lift_orthogonal U
  have hT : R*Rᵀ = 1 := by
    change (Qᵀ*V)*(Qᵀ*V)ᵀ = 1
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc V,hV,Matrix.one_mul]
    exact Matrix.mul_eq_one_comm.mp hQ
  have hE : castR (compressQ M U) * R = R * diagonal (ranked h) := by
    rw [compress_eq,lift_product,lift_product,lift_transpose]
    change (Qᵀ * castR M * Q) * (Qᵀ*V) = _
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Q,hQ,Matrix.one_mul,Matrix.mul_assoc,he,Matrix.mul_assoc]
  let a := (castR (compressQ M U)).diag i
  have h1 : ((ranked h j - a) * R i j)^2 ≤ (offMass (compressQ M U) : ℝ) := by
    rw [←residual_mass _ _ hT _ hE]
    let f := fun u v => ((ranked h v - (castR (compressQ M U)).diag u)*R u v)^2
    exact (single_le_sum (f := f i) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun u => ∑ v, f u v) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
        (mem_univ i))
  have h2 : ((ranked h i - a) * R i j)^2 ≤ (offMass (compressQ M U) : ℝ) := by
    rw [mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _)
      ((sq_le_one_iff_abs_le_one _).mpr (real_entry_unit R hT i j))).trans
        (compression_error M h U hs i)
  have hx (u v z : ℝ) (hu : u^2 ≤ z) (hv : v^2 ≤ z) : (u-v)^2 ≤ 4*z := by
    nlinarith [sq_nonneg (u+v)]
  rw [show (ranked h j - ranked h i)*R i j =
    (ranked h j - a)*R i j - (ranked h i - a)*R i j by ring]
  exact hx _ _ _ h1 h2

theorem projector_bound (M : SquareQ k) (h : (castR M).IsHermitian)
    (U : Rotation k) (hs : Antitone (compressQ M U).diag)
    (V : SquareR k) (hV : V * Vᵀ = 1) (he : castR M * V = V * diagonal (ranked h))
    (S : Fin (k+1) → Bool) {γ : ℝ} (hg : 0 < γ) (hd : separatedRanks (ranked h) S γ) :
    realMass (rankProjector (castR U.mat) S - rankProjector V S) ≤
      (4*(cellsQ k : ℝ)/γ^2)*(offMass (compressQ M U) : ℝ) := by
  let X := (castR U.mat)ᵀ * V
  let r : ℝ := offMass (compressQ M U)
  have hr : 0 ≤ r := Rat.cast_nonneg.mpr (off_nonnegative _)
  rw [projected_mass _ _ (lift_orthogonal U) hV]
  have aux (i j : Fin (k+1)) :
      (((S i).toNat - (S j).toNat : ℝ)*X i j)^2 ≤ 4*r/γ^2 := by
    by_cases hb : S i = S j
    · rw [hb,sub_self,zero_mul]
      simpa using (show 0 ≤ 4*r/γ^2 by positivity)
    have hw : ((S i).toNat - (S j).toNat : ℝ)^2 = 1 := by
      cases hs1 : S i <;> cases hs2 : S j <;> simp_all only [Bool.toNat_false,Bool.toNat_true,
        Nat.cast_zero,Nat.cast_one,not_true_eq_false] <;> norm_num
    rw [mul_pow,hw,one_mul,le_div_iff₀ (by positivity),mul_comm]
    have hl := pow_le_pow_left₀ hg.le (hd i j hb) 2
    rw [sq_abs] at hl
    have hh := mul_le_mul_of_nonneg_right hl (sq_nonneg (X i j))
    have hw := overlap_weight M h U hs V hV he i j
    dsimp only at hw
    rw [mul_pow] at hw
    exact hh.trans hw
  calc
    _ ≤ ∑ _i : Fin (k+1), ∑ _j : Fin (k+1), (4*r/γ^2) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => aux i j
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,cellsQ,Nat.cast_pow,
        Rat.cast_pow,Rat.cast_natCast,r]
      ring

theorem spectral_projector_bound (M : SquareQ k) (h : (castR M).IsHermitian)
    (V : SquareR k) (hV : V * Vᵀ = 1) (he : castR M * V = V * diagonal (ranked h))
    (S : Fin (k+1) → Bool) {γ : ℝ} (hg : 0 < γ) (hd : separatedRanks (ranked h) S γ)
    (t bits fuel : ℕ) :
    let s := spectralRun M t bits fuel
    realMass (rankProjector (castR s.basis.mat) S - rankProjector V S) ≤
      (4*(cellsQ k : ℝ)/γ^2)*(s.residualSq : ℝ) := by
  simp only [spectralRun,storeMatrix_eq]
  exact projector_bound M h _ (ordered_frame _ _ _).1 V hV he S hg hd

theorem real_mass_squeeze (X : ℕ × ℕ → SquareR k) (r : ℕ × ℕ → ℚ) (C : ℝ)
    (hr : Tendsto r atTop (𝓝 0)) (h : ∀ p, realMass (X p) ≤ C*(r p : ℝ)) :
    Tendsto (fun p => realMass (X p)) atTop (𝓝 0) := by
  have ha : Tendsto (fun p => (r p : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hr ε hε
    refine ⟨N,fun p hp => ?_⟩
    simpa only [Rat.dist_eq,Rat.cast_zero,Real.dist_eq] using hN p hp
  have hz (p) : 0 ≤ realMass (X p) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  apply squeeze_zero hz h
  simpa only [mul_zero] using ha.const_mul C

/-- For any union of tied spectral blocks, the squared Frobenius
distance between the computed and true projectors tends to zero. -/
theorem projectors_converge (M : SquareQ k) (hm : Mᵀ = M)
    (V : SquareR k) (hV : V*Vᵀ = 1)
    (he : castR M * V = V * diagonal (ranked (cast_hermitian M hm)))
    (S : Fin (k+1) → Bool)
    (heq : ∀ i j, ranked (cast_hermitian M hm) i = ranked (cast_hermitian M hm) j → S i = S j)
    (t : ℕ) :
    Tendsto (fun p : ℕ × ℕ =>
      realMass (rankProjector (castR (spectralRun M t p.1 p.2).basis.mat) S -
        rankProjector V S)) atTop (𝓝 0) := by
  obtain ⟨γ,hg,hd⟩ := separation_exists _ S heq
  exact real_mass_squeeze
    (fun p => rankProjector (castR (spectralRun M t p.1 p.2).basis.mat) S - rankProjector V S)
    (fun p => (spectralRun M t p.1 p.2).residualSq) (4*(cellsQ k : ℝ)/γ^2)
    (spectral_converges M hm t)
    (fun p => spectral_projector_bound M _ V hV he S hg hd t p.1 p.2)

end Atlas.Preconditioning.Fold.Structured
