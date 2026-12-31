import Atlas.SolverCost
import Atlas.SolverWidths
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Polynomial width of exact rational elimination

A nonzero pivot extends any minor of the new table by one row and
column of the old table. Thus the product of pivots times any current
minor is an original minor. The empty minor gives the common divisor.
Repeated rows are allowed, and a nonzero determinant forces distinct
rows. This controls arbitrary sequences without an a priori depth bound.
-/
namespace Atlas.Discrepancy.Ellipsoid
open Finset Matrix

variable {I P : Type*}

def pivotMinor (D : Data I P) {m : Type} [Fintype m] [DecidableEq m]
    (u : m → I) (v : m → P) : ℚ := (Matrix.of fun a b => D.rows (u a) (v b)).det

def originalMinor (D : Data I P) (x : ℚ) :=
  ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (u : m → I) (v : m → P),
    x = pivotMinor D u v

variable [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]

/-- Finite sequences of legal pivots, in any order. -/
inductive PivotReach (D : Data I P) : Data I P → Prop
  | start : PivotReach D D
  | step {E : Data I P} (h : PivotReach D E) (i : I) (j : P)
      (hne : E.rows i j ≠ 0) : PivotReach D (eliminateQ E i j)

theorem pivot_entry (D : Data I P) (i : I) (j : P) (k : I) (p : P) :
    (eliminateQ D i j).rows k p = D.rows k p - D.rows k j / D.rows i j * D.rows i p := by
  simp [eliminateQ,table_eq]

theorem extend_minor (D : Data I P) (i : I) (j : P) (hp : D.rows i j ≠ 0)
    {m : Type} [Fintype m] [DecidableEq m] (u : m → I) (v : m → P) :
    D.rows i j * pivotMinor (eliminateQ D i j) u v =
    pivotMinor D (Sum.elim (fun _ : Unit => i) u) (Sum.elim (fun _ : Unit => j) v) := by
  let A : Matrix Unit Unit ℚ := Matrix.of fun _ _ => D.rows i j
  let B : Matrix Unit m ℚ := Matrix.of fun _ b => D.rows i (v b)
  let C : Matrix m Unit ℚ := Matrix.of fun a _ => D.rows (u a) j
  let M : Matrix m m ℚ := Matrix.of fun a b => D.rows (u a) (v b)
  let A' : Matrix Unit Unit ℚ := Matrix.of fun _ _ => (D.rows i j)⁻¹
  letI : Invertible A := ⟨A',by ext; simp [A',A,Matrix.mul_apply,hp],
    by ext; simp [A',A,Matrix.mul_apply,hp]⟩
  have hb : Matrix.of (fun a b : Unit ⊕ m =>
      D.rows (Sum.elim (fun _ : Unit => i) u a) (Sum.elim (fun _ : Unit => j) v b)) =
      Matrix.fromBlocks A B C M := by
    ext a b
    cases a <;> cases b <;> rfl
  have hc : M - C * ⅟ A * B =
      Matrix.of (fun a b => (eliminateQ D i j).rows (u a) (v b)) := by
    ext a b
    change (M - C * A' * B) a b = (eliminateQ D i j).rows (u a) (v b)
    simp [M,C,A',B,Matrix.mul_apply,pivot_entry,div_eq_mul_inv]
  unfold pivotMinor
  rw [hb,det_fromBlocks₁₁,det_unique A,hc]
  rfl

theorem pivot_products {D E : Data I P} (h : PivotReach D E) :
    ∃ w : ℚ, w ≠ 0 ∧ ∀ {m : Type} [Fintype m] [DecidableEq m] (u : m → I) (v : m → P),
      originalMinor D (w * pivotMinor E u v) := by
  induction h with
  | start =>
    refine ⟨1,one_ne_zero,?_⟩
    intro m fm dm u v
    exact ⟨m,fm,dm,u,v,one_mul _⟩
  | @step E _ i j hp ih =>
    obtain ⟨w,hw,h⟩ := ih
    refine ⟨w*E.rows i j,mul_ne_zero hw hp,?_⟩
    intro m fm dm u v
    rw [mul_assoc,extend_minor E i j hp u v]
    exact h _ _

theorem pivot_ratios {D E : Data I P} (h : PivotReach D E) :
    ∃ w : ℚ, w ≠ 0 ∧ originalMinor D w ∧
      ∀ i j, originalMinor D (w * E.rows i j) := by
  obtain ⟨w,hw,hm⟩ := pivot_products h
  refine ⟨w,hw,?_,fun i j => ?_⟩
  · simpa only [pivotMinor,det_isEmpty,mul_one] using
      hm (Empty.elim : Empty → I) (Empty.elim : Empty → P)
  · simpa only [pivotMinor,det_unique,Matrix.of_apply] using
      hm (fun _ : Unit => i) (fun _ : Unit => j)

theorem pivot_bias {D E : Data I P} (h : PivotReach D E) : E.bias = D.bias := by
  induction h with
  | start => rfl
  | step _ _ _ _ ih => exact ih

def scaleBits (n p B : ℕ) := B*p*n
def minorBits (n p B : ℕ) := n*n + (B + scaleBits n p B)*n + scaleBits n p B*n
def pivotBits (n p B : ℕ) := minorBits n p B + minorBits n p B + B

/- The product of all entry denominators is an admissible scale.
It is used only in the bound, never computed by the solver. -/
omit [LinearOrder I] [LinearOrder P] in
theorem clear_rows {B : ℕ} {D : Data I P} (hD : encoded B D) :
    let L := scaleBits (Fintype.card I) (Fintype.card P) B
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^L ∧ ∃ A : I → P → ℤ,
      (∀ i j, (A i j : ℚ) = (d:ℚ) * D.rows i j) ∧
      (∀ i j, |A i j| ≤ (2:ℤ)^(B+L)) := by
  intro L
  let d := ∏ i, ∏ j, (D.rows i j).den
  have hd : 0 < d := prod_pos fun _ _ => prod_pos fun _ _ => Rat.den_pos _
  have hl : d ≤ 2^L := by
    have hp (i : I) : (∏ j, (D.rows i j).den) ≤ ∏ _ : P, 2^B :=
      prod_le_prod' fun j _ => (hD.1 i j).2
    have h := prod_le_prod' (s:=univ) fun i _ => hp i
    simpa only [L,d,scaleBits,prod_const,card_univ,pow_mul] using h
  have he (i : I) (j : P) : ∃ a : ℤ, (a : ℚ) = (d:ℚ)*D.rows i j := by
    have hv : (D.rows i j).den ∣ d :=
      (dvd_prod_of_mem (fun j => (D.rows i j).den) (mem_univ j)).trans
        (dvd_prod_of_mem (fun i => ∏ j, (D.rows i j).den) (mem_univ i))
    obtain ⟨c,hc⟩ := hv
    refine ⟨(D.rows i j).num * c,?_⟩
    rw [hc,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,← Rat.mul_den_eq_num]
    ring
  choose A hA using he
  refine ⟨d,hd,hl,A,hA,?_⟩
  intro i j
  have hq : |(A i j : ℚ)| ≤ (2:ℚ)^(B+L) := by
    rw [hA,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_comm,pow_add]
    exact mul_le_mul (size_abs B _ (hD.1 i j)) (by exact_mod_cast hl) (Nat.cast_nonneg _)
      (by positivity)
  rw [← Int.cast_abs] at hq
  exact_mod_cast hq

theorem integer_det_width {m : Type} [Fintype m] [DecidableEq m] {C : ℕ}
    (A : Matrix m m ℤ) (ha : ∀ i j, |A i j| ≤ (2:ℤ)^C) :
    A.det.natAbs ≤ 2^(Fintype.card m * Fintype.card m + C * Fintype.card m) := by
  let n := Fintype.card m
  have hf : n.factorial ≤ 2^(n*n) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n)).le _)
  have h : |A.det| ≤ (n.factorial : ℤ) * ((2:ℤ)^C)^n := by
    rw [← nsmul_eq_mul]
    exact Matrix.det_le (abv:=AbsoluteValue.abs) ha
  have hk : |A.det| ≤ (2:ℤ)^(n*n + C*n) := by
    rw [pow_add,pow_mul _ C n]
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (by positivity))
  rw [← Int.natCast_natAbs] at hk
  exact_mod_cast hk

/- Every original minor admits a representation with polynomially bounded
integer numerator and denominator. Repeated row indices give determinant zero. -/
omit [LinearOrder I] [LinearOrder P] in
theorem original_minor_size {B : ℕ} {D : Data I P} (hD : encoded B D)
    {x : ℚ} (h : originalMinor D x) :
    sized (minorBits (Fintype.card I) (Fintype.card P) B) x := by
  by_cases hx : x = 0
  · rw [hx];exact zero_size _
  obtain ⟨m,fm,dm,u,v,rfl⟩ := h
  let n := Fintype.card I
  let p := Fintype.card P
  let L := scaleBits n p B
  have hu : Function.Injective u := by
    intro i j hij
    by_contra hne
    apply hx
    apply det_zero_of_row_eq hne
    funext k
    simp [hij]
  have hm : Fintype.card m ≤ n := Fintype.card_le_of_injective u hu
  obtain ⟨d,hd,hl,A,hA,ha⟩ := clear_rows hD
  let Z := Matrix.of fun i j => A (u i) (v j)
  let Q := Matrix.of fun i j => D.rows (u i) (v j)
  have hz : (Z.det:ℚ) = (d:ℚ)^Fintype.card m * Q.det := by
    have he : (Int.castRingHom ℚ).mapMatrix Z = (d:ℚ) • Q := by
      ext i j
      exact hA _ _
    rw [← det_smul,← he,← RingHom.map_det]
    rfl
  have hn := integer_det_width (C:=B+L) Z (fun i j => ha _ _)
  have hq : d^Fintype.card m ≤ 2^(L*Fintype.card m) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hl _
  have hb := size_div (size_int hn) (size_nat hq)
  rw [hz,Nat.cast_pow,mul_comm _ Q.det, mul_div_cancel_right₀ _ (by positivity)] at hb
  refine sized_mono ?_ hb
  unfold minorBits
  gcongr

theorem pivot_size {B : ℕ} {D E : Data I P} (hD : encoded B D) (h : PivotReach D E) :
    encoded (pivotBits (Fintype.card I) (Fintype.card P) B) E := by
  obtain ⟨w,hw,hden,hnum⟩ := pivot_ratios h
  constructor
  · intro i j
    have hb := size_div (original_minor_size hD (hnum i j)) (original_minor_size hD hden)
    rw [mul_comm w, mul_div_cancel_right₀ _ hw] at hb
    exact sized_mono (Nat.le_add_right _ B) hb
  · intro j
    rw [pivot_bias h]
    exact sized_mono (Nat.le_add_left _ _) (hD.2 j)

/-- The arithmetic values computed while forming each elimination entry,
including the quotient and the product before subtraction. -/
theorem pivot_arithmetic_size {B : ℕ} {D E : Data I P} (hD : encoded B D) (h : PivotReach D E)
    (i : I) (j : P) (k : I) (p : P) :
    let w := pivotBits (Fintype.card I) (Fintype.card P) B
    let r := E.rows k j / E.rows i j
    sized (w+w) r ∧ sized (w+w+w) (r * E.rows i p) ∧
      sized (w+(w+w+w)+1) ((eliminateQ E i j).rows k p) := by
  have he := (pivot_size hD h).1
  have hr := size_div (he k j) (he i j)
  have hp := size_mul hr (he i p)
  exact ⟨hr,hp,by rw [pivot_entry]; exact size_sub (he k p) hp⟩

/-- A trace of the input table and pivot flag at every iteration of rankLoop. -/
def rankTrace : List I → Data I P → List (Data I P × Bool)
  | [], _ => []
  | i::s, E =>
    if h : (pivotsQ E i).Nonempty then
      (E,true)::rankTrace s (eliminateQ E i ((pivotsQ E i).min' h))
    else (E,false)::rankTrace s E

theorem rankTrace_spec {D E : Data I P} (h : PivotReach D E) (s : List I) :
    (rankTrace s E).length = s.length ∧
    ((rankTrace s E).filter Prod.snd).length = rankLoop s E ∧
    ∀ x ∈ rankTrace s E, PivotReach D x.1 := by
  induction s generalizing E with
  | nil => simp [rankTrace,rankLoop]
  | cons i s ih =>
    rw [rankTrace,rankLoop]
    split
    · next hp =>
      let j := (pivotsQ E i).min' hp
      have hj : E.rows i j ≠ 0 := (mem_filter.mp ((pivotsQ E i).min'_mem hp)).2
      obtain ⟨hl,hc,hs⟩ := ih (h.step i j hj)
      simp only [List.length_cons,List.filter_cons,if_true,List.mem_cons]
      refine ⟨congrArg Nat.succ hl,congrArg Nat.succ hc,?_⟩
      rintro _ (rfl|hm)
      · exact h
      · exact hs _ hm
    · obtain ⟨hl,hc,hs⟩ := ih h
      simp only [List.length_cons,List.filter_cons,Bool.false_eq_true,if_false,List.mem_cons]
      refine ⟨congrArg Nat.succ hl,hc,?_⟩
      rintro _ (rfl|hm)
      · exact h
      · exact hs _ hm

theorem rankQ_trace {B : ℕ} {D : Data I P} (hD : encoded B D) :
    let trace := rankTrace (univ.sort (· ≤ ·)) D
    trace.length = Fintype.card I ∧ (trace.filter Prod.snd).length = rankQ D ∧
      ∀ x ∈ trace, encoded (pivotBits (Fintype.card I) (Fintype.card P) B) x.1 := by
  obtain ⟨hl,hc,hs⟩ := rankTrace_spec (PivotReach.start (D:=D)) (univ.sort (· ≤ ·))
  exact ⟨by simpa using hl,hc,fun x hx => pivot_size hD (hs x hx)⟩

end Atlas.Discrepancy.Ellipsoid
