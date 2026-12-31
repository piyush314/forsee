import Atlas.FoldSolver

/-! A finite sign test for the linear program (9). On a fixed ordering of
the coordinates every tied maximum and minimum is linear. Thresholding a
direction preserves the chosen maximizers and minimizers. Thus it suffices
to check the 2^K indicator directions. This computes the sign, not the
magnitude, of the optimum. -/
namespace Atlas.Preconditioning.Fold
open Finset
variable {m n k : ℕ}

abbrev Rows (m k : ℕ) := Fin m → Fin (k+1) → ℚ

structure Face (k : ℕ) where
  weight : ℚ
  keys : Finset (Fin (k+1))
  active : keys.Nonempty

def peakFace (x : Fin (k+1) → ℚ) : Face k :=
  ⟨peak x,univ.filter fun i => x i ^ 2 = peak x,by
    obtain ⟨i,hi,h⟩ := exists_mem_eq_sup' univ_nonempty (fun j => x j ^ 2)
    exact ⟨i,mem_filter.mpr ⟨hi,h.symm⟩⟩⟩

def powerFace (x : Fin (k+1) → ℚ) (i : Fin (k+1)) : Face k :=
  ⟨x i ^ 2,{i},singleton_nonempty i⟩

structure Term (k : ℕ) where
  coeff : ℚ
  a : Face k
  b : Face k

/-- Expand the two peak-energy terms and the peak-peak product in (8). -/
def terms (A : Rows m k) (B : Rows n k) (c e : ℚ) : List (Term k) :=
  (List.finRange m).flatMap fun i => (List.finRange n).flatMap fun j =>
    let a := peakFace (A i)
    let b := peakFace (B j)
    ⟨e,a,b⟩ :: ((List.finRange (k+1)).flatMap fun l =>
      [⟨c,a,powerFace (B j) l⟩,⟨c,powerFace (A i) l,b⟩])

def Term.mass (t : Term k) := 2 * t.coeff * t.a.weight * t.b.weight

def Term.diff {F : Type*} [LinearOrder F] [Sub F] (t : Term k) (d : Fin (k+1) → F) :=
  t.a.keys.sup' t.a.active d - t.b.keys.inf' t.b.active d

def slopeQ (ts : List (Term k)) (d : Fin (k+1) → ℚ) :=
  (ts.map fun t => t.mass * t.diff d).sum

noncomputable section
def slopeR (ts : List (Term k)) (d : Fin (k+1) → ℝ) :=
  (ts.map fun t => (t.mass:ℝ) * t.diff d).sum
end

def indicatorQ (S : Finset (Fin (k+1))) : Fin (k+1) → ℚ := fun i => if i ∈ S then 1 else 0

def identityTest (ts : List (Term k)) : Bool :=
  decide (∀ S, 0 ≤ slopeQ ts (indicatorQ S))

theorem slope_cast (ts : List (Term k)) (d : Fin (k+1) → ℚ) :
    (slopeQ ts d : ℝ) = slopeR ts (fun i => (d i : ℝ)) := by
  induction ts with
  | nil => simp [slopeQ,slopeR]
  | cons t ts ih =>
    have h1 : (↑(t.a.keys.sup' t.a.active d) : ℝ) =
        t.a.keys.sup' t.a.active (fun i => (d i:ℝ)) := by
      obtain ⟨i,hi,h⟩ := exists_mem_eq_sup' t.a.active d
      exact le_antisymm (h ▸ le_sup' (fun j => (d j:ℝ)) hi : (↑(t.a.keys.sup' t.a.active d) : ℝ) ≤ _)
        (sup'_le _ _ fun j hj => Rat.cast_mono (le_sup' d hj))
    have h2 : (↑(t.b.keys.inf' t.b.active d) : ℝ) =
        t.b.keys.inf' t.b.active (fun i => (d i:ℝ)) := by
      obtain ⟨i,hi,h⟩ := exists_mem_eq_inf' t.b.active d
      apply le_antisymm (le_inf' _ _ fun j hj => Rat.cast_mono (inf'_le d hj))
      rw [h]
      exact inf'_le (fun j => (d j:ℝ)) hi
    simp only [slopeQ,slopeR,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,
      Term.diff,Rat.cast_sub,h1,h2] at ih ⊢
    rw [ih]

/-- Telescoping increments of a finite set of levels. -/
theorem increments (S : Finset ℝ) (b : ℝ) (hb : ∀ x ∈ S, b ≤ x) :
    ∃ w : ℝ → ℝ, (∀ z ∈ S, 0 ≤ w z) ∧
      ∀ x ∈ S, x = b + ∑ z ∈ S, w z * (if z ≤ x then 1 else 0) := by
  induction S using Finset.induction_on_min generalizing b with
  | h0 => exact ⟨fun _ => 0,by simp,by simp⟩
  | step a s smaller ih =>
    have ha : a ∉ s := fun h => lt_irrefl _ (smaller a h)
    obtain ⟨w,hw,he⟩ := ih a (fun x hx => (smaller x hx).le)
    let v := fun x => if x = a then a - b else w x
    have same (x : ℝ) (hx : x ∈ s) : v x = w x := if_neg (smaller x hx).ne'
    refine ⟨v,?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | h
      · simpa [v] using hb z (mem_insert_self _ _)
      rw [same z h];exact hw z h
    · intro x hx
      have le : a ≤ x := by rcases mem_insert.mp hx with rfl | h; exact le_rfl;exact (smaller _ h).le
      rw [sum_insert ha,if_pos le,show v a = a-b from if_pos rfl,mul_one]
      rcases mem_insert.mp hx with rfl | h
      · rw [sum_eq_zero (fun y hy => by rw [if_neg (not_le.mpr (smaller y hy)),mul_zero])]
        ring
      rw [sum_congr (s₂ := s) (g := fun z => w z * (if z ≤ x then 1 else 0))
        rfl (fun z hz => by rw [same z hz])]
      linarith [he x h]

noncomputable section

def level (d : Fin (k+1) → ℝ) (z : ℝ) : Fin (k+1) → ℝ :=
  fun i => if z ≤ d i then 1 else 0

theorem level_mono (d : Fin (k+1) → ℝ) (z : ℝ) (i j : Fin (k+1)) (le : d i ≤ d j) :
    level d z i ≤ level d z j := by
  unfold level
  split_ifs <;> first | linarith

theorem Term.layers (t : Term k) (d : Fin (k+1) → ℝ) (S : Finset ℝ) (b : ℝ) (w : ℝ → ℝ)
    (h : ∀ i, d i = b + ∑ z ∈ S, w z * level d z i) :
    t.diff d = ∑ z ∈ S, w z * t.diff (level d z) := by
  obtain ⟨i,hi,ei⟩ := exists_mem_eq_sup' t.a.active d
  obtain ⟨j,hj,ej⟩ := exists_mem_eq_inf' t.b.active d
  have e (z : ℝ) : t.diff (level d z) = level d z i - level d z j := by
    unfold Term.diff
    congr 1
    · exact le_antisymm (sup'_le _ _ fun l hl =>
        level_mono d z l i ((le_sup' d hl).trans_eq ei)) (le_sup' _ hi)
    · exact le_antisymm (inf'_le _ hj) (le_inf' _ _ fun l hl =>
        level_mono d z j l (ej.symm.le.trans (inf'_le d hl)))
  simp_rw [e,mul_sub]
  rw [Term.diff,ei,ej,sum_sub_distrib]
  linarith only [h i,h j]

theorem slope_layers (ts : List (Term k)) (d : Fin (k+1) → ℝ) (S : Finset ℝ) (b : ℝ)
    (w : ℝ → ℝ) (h : ∀ i, d i = b + ∑ z ∈ S, w z * level d z i) :
    slopeR ts d = ∑ z ∈ S, w z * slopeR ts (level d z) := by
  induction ts with
  | nil => simp [slopeR]
  | cons t ts ih =>
    simp only [slopeR,List.map_cons,List.sum_cons] at ih ⊢
    simp_rw [mul_add]
    rw [sum_add_distrib,← ih,Term.layers t d S b w h,mul_sum]
    congr 1
    exact sum_congr rfl fun z _ => by ring

/-- A rational decision for nonnegativity in every real direction. The
constant component drops out, including when all coordinates coincide. -/
theorem identityTest_spec (ts : List (Term k)) :
    identityTest ts = true ↔ ∀ d, 0 ≤ slopeR ts d := by
  rw [identityTest,decide_eq_true_eq]
  constructor
  · intro h d
    let S := univ.image d
    have hs : S.Nonempty := univ_nonempty.image d
    obtain ⟨w,hw,he⟩ := increments S (S.min' hs) (fun x hx => min'_le _ x hx)
    rw [slope_layers ts d S (S.min' hs) w (fun i => he _ (mem_image_of_mem d (mem_univ i)))]
    refine sum_nonneg fun z hz => mul_nonneg (hw z hz) ?_
    have a := Rat.cast_nonneg (K := ℝ) |>.mpr (h (univ.filter fun i => z ≤ d i))
    rw [slope_cast] at a
    simpa [indicatorQ,level,apply_ite] using a
  · intro h S
    apply (Rat.cast_nonneg (K := ℝ)).mp
    rw [slope_cast]
    exact h _

end
end Atlas.Preconditioning.Fold
