import Atlas.ComplexityGraph

/-! A verifier for explicitly materialized matrices. Signed integers are
stored as p − q. For rational data, the matrix and threshold can be read
with a common positive denominator (its square for a dynamic threshold).
All tests take place after clearing this scale. There is no real-arithmetic
instruction in the verifier. -/
namespace Atlas.Discrepancy.BitModel
open Finset
abbrev ZPair := ℕ × ℕ
abbrev SignedRow := List ZPair
abbrev MatrixData := List Bool × List SignedRow × ZPair

noncomputable def evalZ (x : ZPair) : ℝ := (x.1 : ℝ) - x.2
def signedBit (x : ZPair) (b : Bool) := if b then x else (x.2,x.1)
def squaredZ (x : ZPair) := (x.1*x.1 + x.2*x.2, 2*x.1*x.2)
def totalZ (xs : List ZPair) := ((xs.map Prod.fst).sum, (xs.map Prod.snd).sum)
def testFour (x t : ZPair) := decide (x.1 + 4*t.2 ≤ x.2 + 4*t.1)

theorem signedBit_fast : Fast (fun x : ZPair × Bool => signedBit x.1 x.2) := by
  have h : Fast (fun x : ZPair × Bool => x.1) := .prim .fst
  exact (Fast.prim .snd).branchOn h (h.out₂.zipOut h.out₁)

theorem squaredZ_fast : Fast squaredZ := by
  have a : Fast (fun x : ZPair => x.1) := .prim .fst
  have b : Fast (fun x : ZPair => x.2) := .prim .snd
  exact ((a.mul a).add (b.mul b)).zipOut (((Fast.fixed 2).mul a).mul b)

theorem totalZ_fast : Fast totalZ :=
  (Fast.prim .fst).mapList.sumOf.zipOut (Fast.prim .snd).mapList.sumOf

theorem testFour_fast : Fast (fun x : ZPair × ZPair => testFour x.1 x.2) := by
  have h : Fast (fun x : ZPair × ZPair => x) := .prim .copy
  exact (h.out₁.out₁.add ((Fast.fixed 4).mul h.out₂.out₂)).compare
    (h.out₁.out₂.add ((Fast.fixed 4).mul h.out₂.out₁))

theorem signedBit_value (x : ZPair) (b : Bool) :
    evalZ (signedBit x b) = evalZ x * (2*signError b) := by
  cases b <;> simp [signedBit,evalZ,signError]
  ring

theorem squaredZ_value (x : ZPair) : evalZ (squaredZ x) = (evalZ x)^2 := by
  simp [squaredZ,evalZ]
  ring

theorem totalZ_value (xs : List ZPair) :
    evalZ (totalZ xs) = (xs.map evalZ).sum := by
  induction xs with
  | nil => simp [evalZ,totalZ]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    simp [totalZ,evalZ]
    ring

theorem testFour_iff (x t : ZPair) :
    testFour x t = true ↔ evalZ x ≤ 4*evalZ t := by
  have h : x.1 + 4*t.2 ≤ x.2 + 4*t.1 ↔ (x.1 : ℝ) + 4*t.2 ≤ x.2 + (4:ℝ)*t.1 := by
    norm_cast
  rw [testFour,decide_eq_true_eq,h]
  unfold evalZ
  constructor <;> intro h <;> linarith

theorem zip_vectors {A B : Type} {n : ℕ} (a : Fin n → A) (b : Fin n → B) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn (fun i => (a i,b i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ,ih]

def rowDot (b : List Bool) (xs : SignedRow) :=
  totalZ ((xs.zip b).map (fun x => signedBit x.1 x.2))

theorem rowDot_fast : Fast (fun x : List Bool × SignedRow => rowDot x.1 x.2) :=
  (((Fast.prim .snd).listZip (.prim .fst)).thenDo signedBit_fast.mapList).thenDo totalZ_fast

theorem rowDot_eval {n : ℕ} (b : Fin n → Bool) (w : Fin n → ZPair) :
    evalZ (rowDot (List.ofFn b) (List.ofFn w)) =
      2 * ∑ i, signError (b i) * evalZ (w i) := by
  rw [rowDot,totalZ_value,zip_vectors,List.map_ofFn,List.map_ofFn,List.sum_ofFn,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Function.comp_apply,signedBit_value]
  ring

/-- For the static case take a second dot product. For the dynamic case
square each row product and add. Rows in the latter code are columns of W. -/
def encodedScore (static : Bool) (b : List Bool) (rows : List SignedRow) :=
  let u := rows.map (rowDot b)
  if static then rowDot b u else totalZ (u.map squaredZ)

theorem encodedScore_fast (static : Bool) :
    Fast (fun x : List Bool × List SignedRow => encodedScore static x.1 x.2) :=
  (Fast.fixed static).branchOn (((Fast.prim .fst).zipOut rowDot_fast.each).thenDo rowDot_fast)
    ((rowDot_fast.each.thenDo squaredZ_fast.mapList).thenDo totalZ_fast)

def packed {m n : ℕ} (w : Fin m → Fin n → ZPair) := List.ofFn fun j => List.ofFn (w j)

noncomputable def readMatrix {m n : ℕ} (w : Fin m → Fin n → ZPair) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j i => evalZ (w j i)

theorem encodedScore_static {n : ℕ} (b : Fin n → Bool) (w : Fin n → Fin n → ZPair) :
    evalZ (encodedScore true (List.ofFn b) (packed w)) =
      4 * quad (readMatrix w) (fun i => signError (b i)) := by
  simp only [encodedScore,if_true,packed,List.map_ofFn,rowDot_eval,Function.comp_apply,quad,
    readMatrix,Matrix.of_apply]
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [mul_sum]
  apply sum_congr rfl
  intros
  ring

theorem encodedScore_dynamic {m n : ℕ} (b : Fin n → Bool) (w : Fin m → Fin n → ZPair) :
    evalZ (encodedScore false (List.ofFn b) (packed w)) =
      4 * loss (readMatrix w).transpose 0 (fun i => signError (b i)) := by
  simp only [encodedScore,Bool.false_eq_true,if_false,packed,List.map_ofFn,totalZ_value,
    List.sum_ofFn,Function.comp_apply,squaredZ_value,rowDot_eval,loss,energy,imageVec,Pi.zero_apply,
    zero_add,readMatrix,Matrix.transpose_apply,Matrix.of_apply]
  rw [mul_sum]
  apply sum_congr rfl
  intros
  ring

def matrixDim (a : MatrixData) := a.1.length
def matrixRows (a : MatrixData) := a.2.1
def matrixLevel (a : MatrixData) := a.2.2

def rowCount (static : Bool) (a : MatrixData) :=
  if static then matrixDim a else (matrixRows a).length

def isRectangle (static : Bool) (a : MatrixData) :=
  decide ((matrixRows a).length = rowCount static a) &&
    (matrixRows a).all (fun r => decide (r.length = matrixDim a))

theorem isRectangle_fast (static : Bool) : Fast (isRectangle static) := by
  have h : Fast (fun a : MatrixData => a) := .prim .copy
  have hr : Fast (fun x : ℕ × SignedRow => x) := .prim .copy
  exact (h.out₂.out₁.length.same
    ((Fast.fixed static).branchOn h.out₁.length h.out₂.out₁.length)).both
    ((h.out₁.length.zipOut h.out₂.out₁).thenDo (hr.out₂.length.same hr.out₁).every)

theorem pack_exists {m n : ℕ} (rows : List SignedRow) (hm : rows.length = m)
    (hn : ∀ r ∈ rows, r.length = n) :
    ∃ w : Fin m → Fin n → ZPair, rows = packed w := by
  subst m
  have hv (i : Fin rows.length) : ∃ f : Fin n → ZPair, List.ofFn f = rows.get i := by
    generalize he : rows.get i = r
    have hr : r.length = n := hn r (he ▸ List.get_mem rows i)
    subst n
    exact ⟨r.get,List.ofFn_get _⟩
  choose w hw using hv
  exact ⟨w,by unfold packed;rw [funext hw,List.ofFn_get]⟩

theorem packed_inj {m n : ℕ} {x y : Fin m → Fin n → ZPair} (h : packed x = packed y) :
    x = y := by
  have hx := List.ofFn_injective h
  funext i
  exact List.ofFn_injective (congrFun hx i)

def StaticYes (a : MatrixData) :=
  ∃ w : Fin (matrixDim a) → Fin (matrixDim a) → ZPair, matrixRows a = packed w ∧
    ∃ b : Fin (matrixDim a) → Bool,
      quad (readMatrix w) (fun i => signError (b i)) ≤ evalZ (matrixLevel a)

def DynamicYes (a : MatrixData) :=
  ∃ w : Fin (matrixRows a).length → Fin (matrixDim a) → ZPair, matrixRows a = packed w ∧
    ∃ b : Fin (matrixDim a) → Bool,
      loss (readMatrix w).transpose 0 (fun i => signError (b i)) ≤ evalZ (matrixLevel a)

def matrixCheck (static : Bool) (x : MatrixData × List Bool) :=
  isRectangle static x.1 && decide (x.2.length = matrixDim x.1) &&
    testFour (encodedScore static x.2 (matrixRows x.1)) (matrixLevel x.1)

theorem matrixCheck_fast (static : Bool) : Fast (matrixCheck static) := by
  have h : Fast (fun x : MatrixData × List Bool => x) := .prim .copy
  exact ((h.out₁.thenDo (isRectangle_fast static)).both (h.out₂.length.same h.out₁.out₁.length)).both
    ((((h.out₂.zipOut h.out₁.out₂.out₁).thenDo (encodedScore_fast static)).zipOut
      h.out₁.out₂.out₂).thenDo testFour_fast)

theorem rectangular_packed {m n : ℕ} (w : Fin m → Fin n → ZPair) :
    (packed w).length = m ∧ ∀ r ∈ packed w, r.length = n := by
  simp [packed,List.mem_ofFn]

theorem matrixDim_width (a : MatrixData) : matrixDim a ≤ width a :=
  (width_len a.1).trans (by change width a.1 ≤ width (a.1,a.2);rw [width_pair];omega)

theorem static_membership : InNP StaticYes := by
  refine ⟨_,_,.var,matrixCheck_fast true,fun a => ?_⟩
  simp only [matrixCheck,Bool.and_eq_true,decide_eq_true_eq,testFour_iff,isRectangle,rowCount,
    if_true,List.all_eq_true]
  constructor
  · rintro ⟨w,hw,b,hb⟩
    refine ⟨List.ofFn b,by rw [List.length_ofFn];exact matrixDim_width a,⟨?_,List.length_ofFn⟩,?_⟩
    · rw [hw];exact rectangular_packed w
    · rw [hw,encodedScore_static]; exact mul_le_mul_of_nonneg_left hb (by norm_num)
  · rintro ⟨bs,_,⟨⟨hm,hn⟩,hl⟩,he⟩
    obtain ⟨b,rfl⟩ := vector_mask _ _ hl
    obtain ⟨w,hw⟩ := pack_exists _ hm hn
    rw [hw,encodedScore_static] at he
    exact ⟨w,hw,b,by linarith⟩

theorem dynamic_membership : InNP DynamicYes := by
  refine ⟨_,_,.var,matrixCheck_fast false,fun a => ?_⟩
  simp only [matrixCheck,Bool.and_eq_true,decide_eq_true_eq,testFour_iff,isRectangle,rowCount,
    Bool.false_eq_true,if_false,List.all_eq_true]
  constructor
  · rintro ⟨w,hw,b,hb⟩
    refine ⟨List.ofFn b,by rw [List.length_ofFn];exact matrixDim_width a,⟨?_,List.length_ofFn⟩,?_⟩
    · exact ⟨trivial,hw.symm ▸ (rectangular_packed w).2⟩
    · rw [hw,encodedScore_dynamic]; exact mul_le_mul_of_nonneg_left hb (by norm_num)
  · rintro ⟨bs,_,⟨⟨hm,hn⟩,hl⟩,he⟩
    obtain ⟨b,rfl⟩ := vector_mask _ _ hl
    obtain ⟨w,hw⟩ := pack_exists (matrixRows a) rfl hn
    rw [hw,encodedScore_dynamic] at he
    exact ⟨w,hw,b,by linarith⟩

end Atlas.Discrepancy.BitModel
