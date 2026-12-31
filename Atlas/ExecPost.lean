import Atlas.ExecPostScan
/-! The traced postprocessor computes rank, eliminates fractional directions,
and finishes the cached endpoint scan. Its output projects to roundQ.
The length bound is the original postBudget. Every recorded operand fits
an input-dependent polynomial width, so gate costs need no trace premise. -/
namespace Atlas.Discrepancy.Execution
open Ellipsoid BitCost Finset Post
variable {I P : Type*} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]

def postLimit (n p : ℕ) := postBudget n p

def postWidth (n p B S : ℕ) :=
  let R := reductionBits n p B S
  n + 3*pivotBits n p B + moveBits n p B R + scanCostBits p B R (scanBits n B R) + 1

def postRun (D : Data I P) (x : I → ℚ) : (I → ℚ) × List Op :=
  let n := Fintype.card I
  let r := rankRun D
  let z := reduceRun D r.1 n x
  let y := table z.1
  let s := (fractionalQ y).sort (· ≤ ·)
  let g := residualRun D y
  let t := scanRun D s y (table g.1)
  (t.1,r.2 ++ z.2 ++ fracTests y ++ g.2 ++ t.2)

theorem post_run_spec (D : Data I P) (x : I → ℚ) :
    (postRun D x).1 = roundQ D x ∧
    (postRun D x).2.length ≤ postLimit (Fintype.card I) (Fintype.card P) := by
  constructor
  · simp only [postRun,roundQ,(rank_run_spec _).1,(reduce_run_spec _ _ _ _).1,
      residual_eq,(scan_run_spec _ _ _ _).1]
  let n := Fintype.card I
  let p := Fintype.card P
  let r := rankRun D
  let z := reduceRun D r.1 n x
  let y := table z.1
  let g := residualRun D y
  let s := (fractionalQ y).sort (· ≤ ·)
  have hr : r.2.length ≤ n * rankCharge n p := (rank_run_spec D).2
  have hz : z.2.length ≤ n * reduceBudget n p := (reduce_run_spec _ _ _ _).2
  have ht : s.length ≤ n := by unfold s;rw [length_sort];exact card_le_univ _
  have hc : (scanRun D s y (table g.1)).2.length ≤ n * (10*p+1) :=
    (scan_run_spec _ _ _ _).2.trans (Nat.mul_le_mul_right _ ht)
  have hf : (fracTests y).length ≤ 2*n := frac_len _
  have hg : g.2.length ≤ 2*n*p := residual_len _ _
  change (r.2 ++ z.2 ++ fracTests y ++ g.2 ++ (scanRun D s y (table g.1)).2).length ≤ postLimit n p
  simp only [List.length_append,postLimit,postBudget,scanBudget]
  omega

theorem post_run_legal {B S : ℕ} {D : Data I P} {x : I → ℚ}
    (hd : encoded B D) (hx : ∀ i, sized S (x i)) :
    ∀ o ∈ (postRun D x).2, legal (postWidth (Fintype.card I) (Fintype.card P) B S) o := by
  let n := Fintype.card I
  let p := Fintype.card P
  let R := reductionBits n p B S
  let G := scanBits n B R
  let w := n + 3*pivotBits n p B + moveBits n p B R + scanCostBits p B R G
  have hw : moveBits n p B R ≤ w := by unfold w;omega
  have hc : scanCostBits p B R G ≤ w := Nat.le_add_left _ _
  have hwR : R ≤ w := by unfold moveBits at hw;omega
  have hwG : residualBits n B R ≤ w := by unfold scanCostBits G scanBits at hc;omega
  have hr : (rankRun D).1 ≤ n :=
    (rankRows_spec (enumeration I) D).2.1.trans_eq enum_length
  have ht : Within (n+3*pivotBits n p B) (rankRun D).2 := rank_run_legal hd
  have hm := reduce_run_legal hd hr n (common_join hx) (show
    joinBits n S + n*wallBits n (pivotBits n p B) ≤ R from le_rfl) hw
  have hpre := (ht.mono (show n+3*pivotBits n p B ≤ w by unfold w;omega)).append hm
  let y := reduceQ D (rankRun D).1 n x
  have hy : ∀ i, sized R (y i) := reduction_width hd hx _ _ le_rfl
  have hg := residual_legal hd hy hwG
  have hs := scan_run_legal hd (completion_width D R B hd y hy) hc
  change Within w (postRun D x).2
  simp only [postRun,table_eq,(reduce_run_spec _ _ _ _).1,residual_eq]
  exact ((hpre.append (frac_legal hy hwR)).append hg).append hs

theorem post_run_gates {B S : ℕ} {D : Data I P} {x : I → ℚ}
    (hd : encoded B D) (hx : ∀ i, sized S (x i)) :
    let r := postRun D x
    let n := Fintype.card I
    let p := Fintype.card P
    let w := postWidth n p B S
    r.1 = roundQ D x ∧ outputs w r.2 = r.2.map reference ∧
      gateBill w r.2 = (r.2.map (gateCount w)).sum ∧
      gateBill w r.2 ≤ postLimit n p * allowance w := by
  obtain ⟨hv,hl⟩ := post_run_spec D x
  obtain ⟨ho,hb,hu⟩ := trace_spec _ _ (post_run_legal hd hx)
  exact ⟨hv,ho,hb,hu.trans (Nat.mul_le_mul_right _ hl)⟩

open BitModel
theorem rankLimit_poly {n p : ℕ → ℕ} (hn : Poly n) (hp : Poly p) :
    Poly (fun t => rankLimit (n t) (p t)) := by
  simp only [rankLimit,rankCharge]
  repeat' first | assumption | apply Poly.const | apply Poly.plus | apply Poly.times

theorem postLimit_poly {n p : ℕ → ℕ} (hn : Poly n) (hp : Poly p) :
    Poly (fun t => postLimit (n t) (p t)) := by
  simp only [postLimit,postBudget,scanBudget,reduceBudget,pivotCharge,rankCharge]
  repeat' first | assumption | apply Poly.const | apply Poly.plus | apply Poly.times

theorem Post.pivot_poly {n p B : ℕ → ℕ} (hn : Poly n) (hp : Poly p) (hb : Poly B) :
    Poly (fun t => pivotBits (n t) (p t) (B t)) := by
  have h := (hb.times hp).times hn
  have m := ((hn.times hn).plus ((hb.plus h).times hn)).plus (h.times hn)
  exact (m.plus m).plus hb

theorem rankWidth_poly {n p B : ℕ → ℕ} (hn : Poly n) (hp : Poly p) (hb : Poly B) :
    Poly (fun t => rankWidth (n t) (p t) (B t)) :=
  (hn.plus ((Poly.const 3).times (Post.pivot_poly hn hp hb))).plus (.const 1)

theorem postWidth_poly {n p B S : ℕ → ℕ}
    (hn : Poly n) (hp : Poly p) (hb : Poly B) (hs : Poly S) :
    Poly (fun t => postWidth (n t) (p t) (B t) (S t)) := by
  have m := Post.pivot_poly hn hp hb
  have d := hn.times ((m.plus (m.times hn)).plus hn)
  have r := (hs.plus (hs.times hn)).plus (hn.times (d.plus (.const 2)))
  have g := ((hb.plus (hn.times ((r.plus hb).plus (.const 1)))).plus (.const 1)).plus
    (hn.times ((r.plus hb).plus (.const 2)))
  have ga := (((Poly.const 3).times m).plus (hn.times ((d.plus m).plus (.const 1)))).plus m
  have mov := (((hn.plus ga).plus r).plus (.const 1)).plus ((Poly.const 2).times d)
  have sc := (((r.plus (.const 1)).plus hb).plus g).plus (hp.times ((g.plus g).plus (.const 1)))
  exact (((hn.plus ((Poly.const 3).times m)).plus mov).plus sc).plus (.const 1)

end Atlas.Discrepancy.Execution
