import Atlas.StructuredRotations

/-! Rational head alignment by Householder updates. For every requested
column the returned U satisfies Uᵀ W = Q on that column, even if W is an
approximate eigenframe. Orthogonality of W and Q is exact. -/
namespace Atlas.Preconditioning.Fold.Structured
open Finset Matrix
open scoped Matrix
variable {k : ℕ}

def qColumn (M : SquareQ k) (i : Fin (k+1)) : ColumnQ k := fun j => M j i

theorem compose_mat (U V : Rotation k) : (U.composeQ V).mat = U.mat * V.mat := by
  simp [Rotation.composeQ,storeMatrix_eq]

theorem compose_column (U V : Rotation k) (i : Fin (k+1)) :
    qColumn (U.composeQ V).mat i = U.mat *ᵥ qColumn V.mat i := by
  rw [compose_mat]
  rfl

theorem column_dot (U : Rotation k) (i j : Fin (k+1)) :
    (∑ l, qColumn U.mat i l * qColumn U.mat j l) = if i = j then 1 else 0 := by
  have h := congrFun (congrFun U.columnsUnit i) j
  simpa only [Matrix.mul_apply,transpose_apply,qColumn,Matrix.one_apply] using h

theorem column_norm (U : Rotation k) (i : Fin (k+1)) : normalSq (qColumn U.mat i) = 1 := by
  simp only [normalSq,sq,column_dot,if_true]

theorem apply_reflection (v x : ColumnQ k) (i : Fin (k+1)) :
    ((householder v).mat *ᵥ x) i =
      x i - (2 / normalSq v) * v i * ∑ l, v l * x l := by
  simp only [householder,storeMatrix_eq,reflectMatrix,mulVec,dotProduct,of_apply,sub_mul,
    ite_mul,zero_mul,one_mul,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,mul_assoc,mul_sum]

theorem reflection_sends (x y : ColumnQ k) (hn : normalSq x = normalSq y) :
    (householder (x-y)).mat *ᵥ x = y := by
  funext i
  rw [apply_reflection]
  have h : normalSq (x-y) = 2 * ∑ l, (x-y) l * x l := by
    unfold normalSq at *
    simp only [Pi.sub_apply,sum_add_distrib,sum_sub_distrib,sub_mul,sq,mul_sub,
      mul_assoc] at *
    simp_rw [mul_comm (y _) (x _)]
    linear_combination -hn
  by_cases hz : normalSq (x-y) = 0
  · have hlo : (x-y) i ^ 2 ≤ normalSq (x-y) :=
      single_le_sum (fun a _ => sq_nonneg ((x-y) a)) (mem_univ i)
    rw [hz] at hlo
    have e := (sq_nonpos_iff _).mp hlo
    rw [e,mul_zero,zero_mul,sub_zero]
    exact sub_eq_zero.mp e
  · have h1 : (2 / normalSq (x-y)) * (∑ l, (x-y) l*x l) = 1 := by
      rw [div_mul_eq_mul_div,← h,div_self hz]
    rw [mul_right_comm, h1, one_mul,Pi.sub_apply,sub_sub_cancel]

theorem reflection_fixes (x y z : ColumnQ k) (hx : (∑ l, x l*z l) = ∑ l, y l*z l) :
    (householder (x-y)).mat *ᵥ z = z := by
  funext i
  simp only [apply_reflection,Pi.sub_apply,sub_mul,sum_sub_distrib,hx,sub_self,mul_zero,sub_zero]

def aimColumn (W Q L : Rotation k) (i : Fin (k+1)) : Rotation k :=
  let v := materialize (qColumn (L.composeQ W).mat i - qColumn Q.mat i)
  (householder v).composeQ L

def agreesAt (W Q L : Rotation k) (i : Fin (k+1)) :=
  qColumn (L.composeQ W).mat i = qColumn Q.mat i

theorem aim_column (W Q L : Rotation k) (i j : Fin (k+1))
    (h : j = i ∨ agreesAt W Q L j) : agreesAt W Q (aimColumn W Q L i) j := by
  have assoc (R : Rotation k) :
      ((R.composeQ L).composeQ W).mat = (R.composeQ (L.composeQ W)).mat := by
    rw [compose_mat,compose_mat,compose_mat,compose_mat,Matrix.mul_assoc]
  simp only [agreesAt,aimColumn,materialize_eq,assoc,compose_column (householder _) _ _]
  rcases h with rfl|h
  · exact reflection_sends _ _ ((column_norm _ _).trans (column_norm _ _).symm)
  · unfold agreesAt at h
    have he : (∑ l, qColumn (L.composeQ W).mat i l * qColumn (L.composeQ W).mat j l) =
        ∑ l, qColumn Q.mat i l * qColumn (L.composeQ W).mat j l := by
      rw [column_dot,h,column_dot]
    exact (reflection_fixes _ _ _ he).trans h

def aimLoop (W Q : Rotation k) : List (Fin (k+1)) → Rotation k → Rotation k
  | [], L => L
  | i::s,L => aimLoop W Q s (aimColumn W Q L i)

theorem aim_loop (W Q : Rotation k) (s : List (Fin (k+1))) (L : Rotation k)
    (j : Fin (k+1)) (h : j ∈ s ∨ agreesAt W Q L j) : agreesAt W Q (aimLoop W Q s L) j := by
  induction s generalizing L with
  | nil => exact h.resolve_left (List.not_mem_nil)
  | cons i s ih =>
    rw [aimLoop]
    apply ih
    rcases h with hj|hj
    · rcases List.mem_cons.mp hj with hj|hj
      · exact Or.inr (aim_column _ _ _ i _ (Or.inl hj))
      exact Or.inl hj
    exact Or.inr (aim_column _ _ _ i _ (Or.inr hj))

def headIndices (k t : ℕ) := (List.finRange (k+1)).filter fun i => i.val < t

def headRotation (W Q : Rotation k) (t : ℕ) :=
  (aimLoop W Q (headIndices k t) (Rotation.identity k)).transposeQ

theorem head_alignment (W Q : Rotation k) (t : ℕ) (j : Fin (k+1)) (hj : j.val < t) :
    (headRotation W Q t).matᵀ *ᵥ (qColumn W.mat j) = qColumn Q.mat j := by
  have h := aim_loop W Q (headIndices k t) (Rotation.identity k) j
    (Or.inl (by simp [headIndices,hj]))
  rw [agreesAt,compose_column] at h
  simpa only [headRotation,Rotation.transposeQ,transpose_transpose] using h

theorem reflection_count (k t : ℕ) :
    (headIndices k t).length ≤ t := by
  have hx : (headIndices k t).Nodup := (List.nodup_finRange _).filter _
  let S := (headIndices k t).toFinset
  have hs : S.image Fin.val ⊆ range t := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (by simpa [S,headIndices] using ha)
  have hc := card_le_card hs
  rw [card_image_of_injective _ Fin.val_injective,card_range] at hc
  exact (List.toFinset_card_of_nodup hx).symm.le.trans hc

end Atlas.Preconditioning.Fold.Structured
