import Atlas.StructuredMetrics

/-! A direct rational bound for the generated head transform. The proof
uses the diagonal of the compressed Gram. The spectral certificate controls
the difference between those entries and the sorted real eigenvalues. -/
namespace Atlas.Preconditioning.Fold.Structured
open Finset Matrix
open scoped Matrix
variable {m n k : ℕ}

def headSetQ (k t : ℕ) := univ.filter fun i : Fin (k+1) => i.val < t

theorem head_card_le (k t : ℕ) : (headSetQ k t).card ≤ t := by
  have h : headSetQ k t = (headIndices k t).toFinset := by
    ext i; simp [headSetQ,headIndices]
  rw [h]
  exact (List.toFinset_card_le _).trans (reflection_count k t)

theorem sylvester_flat (Q : Rotation k) (h : hadamardQ k = some Q) (i j : Fin (k+1)) :
    Q.mat i j ^ 2 = 1 / ((k:ℚ)+1) := by
  unfold hadamardQ at h
  simp only [Rotation.tryMatrix,storeMatrix_eq] at h
  split at h
  · next hb =>
    split at h
    · obtain rfl := Option.some.inj h
      have hs : ((k+1).sqrt:ℚ)^2 = (k:ℚ)+1 := by exact_mod_cast hb.2
      simp only [of_apply,walshSigns,storeMatrix_eq,div_pow,hs]
      rw [←pow_mul,mul_comm _ 2,pow_mul]
      norm_num
    contradiction
  contradiction

theorem head_peak (C : Rotation k) (x : ColumnQ k) (t : ℕ)
    (hc : ∀ i j, j ∈ headSetQ k t → C.mat i j ^ 2 = 1/((k:ℚ)+1)) :
    peak (fun i => ∑ j, x j * C.mat i j) ≤
      2*t/((k:ℚ)+1)*(∑ j ∈ headSetQ k t, x j ^ 2) +
        2*(∑ j ∈ (headSetQ k t)ᶜ, x j ^ 2) := by
  refine sup'_le _ _ fun i _ => ?_
  let s := headSetQ k t
  have hr : ∑ j, C.mat i j ^ 2 = 1 := by
    simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply,if_true,sq]
      using congrFun (congrFun C.rowsUnit i) i
  have hh : ∑ j ∈ s, C.mat i j ^ 2 ≤ (t:ℚ)/((k:ℚ)+1) := by
    rw [sum_congr rfl (hc i),sum_const,nsmul_eq_mul,mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast head_card_le k t) (by positivity)
  have ht : ∑ j ∈ sᶜ, C.mat i j ^ 2 ≤ 1 := by
    rw [←hr]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have hu := (sum_mul_sq_le_sq_mul_sq s x (C.mat i)).trans
    (mul_le_mul_of_nonneg_left hh (sum_nonneg fun _ _ => sq_nonneg _))
  have hv := (sum_mul_sq_le_sq_mul_sq sᶜ x (C.mat i)).trans
    (mul_le_mul_of_nonneg_left ht (sum_nonneg fun _ _ => sq_nonneg _))
  dsimp only
  rw [mul_div_assoc]
  rw [←sum_add_sum_compl s (fun j => x j * C.mat i j)]
  have hz := sq_nonneg ((∑ j ∈ s, x j * C.mat i j) - ∑ j ∈ sᶜ, x j * C.mat i j)
  nlinarith only [hu,hv,hz]

def projectedPower (A : Rows m k) (W : Rotation k) (s : Finset (Fin (k+1))) :=
  ∑ j ∈ s, ∑ i, left W.gaugePair A i j ^ 2

theorem aligned_ranges (A : Rows m k) (W Q : Rotation k) (t : ℕ) (h : hadamardQ k = some Q) :
    ranges (left (headRotation W Q t).gaugePair A) ≤
      2*t/((k:ℚ)+1)*projectedPower A W (headSetQ k t) +
        2*projectedPower A W (headSetQ k t)ᶜ := by
  let U := headRotation W Q t
  let C := U.transposeQ.composeQ W
  have hc : ∀ i j, j ∈ headSetQ k t → C.mat i j ^ 2 = 1/((k:ℚ)+1) := by
    intro i j hj
    have he : (U.matᵀ * W.mat) i j = Q.mat i j :=
      congrFun (head_alignment W Q t j (mem_filter.mp hj).2) i
    rw [show C.mat = _ from compose_mat _ _,show U.transposeQ.mat = U.matᵀ from rfl,
      he,sylvester_flat _ h]
  have ha : Matrix.of (left W.gaugePair A) * C.matᵀ = Matrix.of (left U.gaugePair A) := by
    rw [show C.mat = _ from compose_mat _ _, show U.transposeQ.mat = U.matᵀ from rfl,
      transpose_mul,transpose_transpose]
    change Matrix.of A * W.mat * (W.matᵀ * U.mat) = Matrix.of A * U.mat
    rw [Matrix.mul_assoc,← Matrix.mul_assoc W.mat,W.rowsUnit,Matrix.one_mul]
  unfold ranges projectedPower
  rw [sum_comm (s := headSetQ k t),sum_comm (s := (headSetQ k t)ᶜ),
    mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [show left U.gaugePair A i = (Matrix.of (left W.gaugePair A) * C.matᵀ) i
    from congrFun ha.symm i]
  exact head_peak C (left W.gaugePair A i) t hc

theorem weighted_projection (A : Rows m k) (B : Rows n k) (W : Rotation k)
    (s : Finset (Fin (k+1))) :
    ∑ j ∈ s, (compressQ (gramQ A B) W).diag j =
    projectedPower A W s + gramWeight A B * projectedPower B W s := by
  have hx {r : ℕ} (X : Rows r k) (j : Fin (k+1)) :
      (W.matᵀ * ((Matrix.of X)ᵀ * Matrix.of X) * W.mat) j j =
        ∑ i, left W.gaugePair X i j ^ 2 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (Matrix.of X),← transpose_mul, Matrix.mul_apply]
    exact sum_congr rfl fun i _ => (sq _).symm
  unfold projectedPower
  rw [mul_sum,← sum_add_distrib,compress_eq]
  unfold gramQ
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  simp only [diag_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hx]

theorem aligned_objective (A : Rows m k) (B : Rows n k) (W Q : Rotation k) (t : ℕ)
    (h : hadamardQ k = some Q) :
    let U := headRotation W Q t
    let D := compressQ (gramQ A B) W
    ranges (left U.gaugePair A) + gramWeight A B * ranges (right U.gaugePair B) ≤
      2*t/((k:ℚ)+1)*(∑ j ∈ headSetQ k t, D.diag j) +
        2*(∑ j ∈ (headSetQ k t)ᶜ, D.diag j) := by
  dsimp only
  rw [rotate_other,weighted_projection,weighted_projection]
  have hμ : 0 ≤ gramWeight A B := div_nonneg (power_nn _) (power_nn _)
  exact (add_le_add (aligned_ranges A W Q t h)
    (mul_le_mul_of_nonneg_left (aligned_ranges B W Q t h) hμ)).trans_eq (by ring)

theorem eq27_computed (A : Rows m k) (B : Rows n k) (Q : Rotation k) (t bits fuel : ℕ)
    (h : hadamardQ k = some Q) :
    let s := spectralRun (gramQ A B) t bits fuel
    let U := headRotation s.basis Q t
    ranges (left U.gaugePair A) + gramWeight A B * ranges (right U.gaugePair B) ≤
      2*t/((k:ℚ)+1)*s.headEnergy + 2*s.tailEnergy := by
  let W := orderedFrame (gramQ A B) bits fuel
  let D := compressQ (gramQ A B) W
  have hs : (∑ j ∈ headSetQ k t, D.diag j) =
      ∑ j : Fin (k+1), if j.val < t then D j j else 0 := sum_filter _ _
  have ht : ∑ j ∈ (headSetQ k t)ᶜ, D.diag j = trace D - ∑ j ∈ headSetQ k t, D.diag j :=
    eq_sub_of_add_eq (sum_compl_add_sum _ _)
  have hh := aligned_objective A B W Q t h
  dsimp only at hh
  rw [ht,hs] at hh
  simp only [spectralRun,storeMatrix_eq]
  exact hh

end Atlas.Preconditioning.Fold.Structured
