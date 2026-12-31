import Atlas.BitCostTransfer
import Atlas.SolverIteration
import Atlas.SolverWall

/-!
# A polynomial width for the solver's scalar ports

Budget names come from SolverIteration, SolverPivot and SolverWall.
The face input exponent is X. The pass index k is bounded by limit.
A single guard bit converts every inclusive sized bound to a strict
word bound. Summing nonnegative exponents saves a max operation and
keeps the proof in BitModel.Poly.
-/
namespace Atlas.Discrepancy.BitCost
open BitModel Ellipsoid

def faceWidth (n B : ℕ) := B+n*(B+1)+1

def setupPorts (n p B E A X : ℕ) : List ℕ :=
  [n,p,B,E,A,X,8,14,precisionLimit n p B E,limit n p B E,
   capBits n p B+A,capBits n p X+A,
   p*(B+B+1),thresholdBits n p B A,A+n*(p*(B+B+1)+1)+(2+n)]

def passPorts (n p X k S G : ℕ) : List ℕ :=
  [S,G,n*(G+S+G+1+1),residualBits n X S,costBits n p X S,
   actionBits n S G,formBits n S G,formBits n S G+formBits n S G,
   rootBits n S G,scaledStepBits n S G,deltaBits n,gridBits n k,
   0+(4+(deltaBits n+deltaBits n))+1,centerBits n S G,shapeBits n S G,
   centerBits n S G+gridBits n k+1,shapeBits n S G+gridBits n k+1]

def postPorts (n p B M H R J : ℕ) : List ℕ :=
  [M,M+M,M+M+M,M+(M+M+M)+1,H,n*(H+M+1),n*(H+M+1)+M,
   R,R+1+H,R+1+H+H,R+(R+1+H+H)+1,J,p*(J+J+1),costBits n p B R]

def ports (n p B E A : ℕ) : List ℕ :=
  let X := faceWidth n B
  let S := startBits n p B E
  let G := cutBits n p X S
  let M := pivotBits n p B
  let H := eliminationBits n p B
  let R := reductionBits n p B S
  let J := scanBits n B R
  setupPorts n p B E A X ++ passPorts n p X (limit n p B E) S G ++ postPorts n p B M H R J

def widthFor (n p B E A : ℕ) := (ports n p B E A).sum + 1

theorem width_mem {l : List ℕ} {m : ℕ} (h : m ∈ l) : m ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_add_right _ _
    exact (ih hm).trans (Nat.le_add_left _ _)

theorem port_fits {n p B E A m : ℕ} {x : ℚ}
    (h : m ∈ ports n p B E A) (hx : sized m x) :
    fits (widthFor n p B E A) x := guard_bit (sized_mono (width_mem h) hx)

theorem legal_mono {a b : ℕ} (h : a ≤ b) (o : Op) (ho : legal a o) : legal b o := by
  have hp : (2:ℕ)^a ≤ 2^b := Nat.pow_le_pow_right (by decide) h
  cases o <;> simp only [legal,fits] at * <;> omega

theorem setup_poly {n p B E A X : ℕ → ℕ}
    (hn : Poly n) (hp : Poly p) (hb : Poly B) (he : Poly E) (ha : Poly A) (hx : Poly X) :
    Poly (fun t => (setupPorts (n t) (p t) (B t) (E t) (A t) (X t)).sum) := by
  simp only [setupPorts,List.sum_cons,List.sum_nil,limit,iterationBudget,sq]
  have hu := ((hp.plus ((hn.plus hb).times (Poly.const 2))).plus he).plus (Poly.const 1)
  have hr := (hb.plus (hn.times (((Poly.const 0).plus hb).plus (Poly.const 1)))).plus (Poly.const 1)
  have hd := (hx.plus (hn.times (((Poly.const 0).plus hx).plus (Poly.const 1)))).plus (Poly.const 1)
  have hrow := hp.times ((hb.plus hb).plus (Poly.const 1))
  exact (hn.plus
    (hp.plus
    (hb.plus
    (he.plus
    (ha.plus
    (hx.plus
    ((Poly.const 8).plus
    ((Poly.const 14).plus
    (hu.plus
    ((((Poly.const 8192).times (hn.times hn)).times ((hn.plus ((Poly.const 2).times hu)).plus (Poly.const 3))).plus
    (((hp.times ((hr.plus hr).plus (Poly.const 1))).plus ha).plus
    (((hp.times ((hd.plus hd).plus (Poly.const 1))).plus ha).plus
    (hrow.plus
    (((ha.plus (hn.times (hrow.plus (Poly.const 1)))).plus ((Poly.const 2).plus hp)).plus
    (((ha.plus (hn.times (hrow.plus (Poly.const 1)))).plus ((Poly.const 2).plus hn)).plus
    (Poly.const 0))))))))))))))))

theorem pass_poly {n p X k S G : ℕ → ℕ}
    (hn : Poly n) (hp : Poly p) (hx : Poly X) (hk : Poly k) (hs : Poly S) (hg : Poly G) :
    Poly (fun t => (passPorts (n t) (p t) (X t) (k t) (S t) (G t)).sum) := by
  simp only [passPorts,List.sum_cons,List.sum_nil]
  have hr := (hx.plus (hn.times ((hs.plus hx).plus (Poly.const 1)))).plus (Poly.const 1)
  have ha := hn.times ((hs.plus hg).plus (Poly.const 1))
  have hf := hn.times ((hg.plus ha).plus (Poly.const 1))
  have hroot := ((hf.plus hf).plus (Poly.const 1)).plus hf
  have hv := hroot.plus ha
  have hd := (Poly.const 8).plus hn
  have hgrid := (hd.plus hd).plus (hn.plus hk)
  have hamp := ((Poly.const 0).plus ((Poly.const 4).plus (hd.plus hd))).plus (Poly.const 1)
  have hcenter := (hs.plus (hd.plus hv)).plus (Poly.const 1)
  have hshape := ((hamp.plus hs).plus (hd.plus (hv.plus hv))).plus (Poly.const 1)
  exact (hs.plus
    (hg.plus
    ((hn.times ((((hg.plus hs).plus hg).plus (Poly.const 1)).plus (Poly.const 1))).plus
    (hr.plus
    ((hp.times ((hr.plus hr).plus (Poly.const 1))).plus
    (ha.plus
    (hf.plus
    ((hf.plus hf).plus
    (hroot.plus
    (hv.plus
    (hd.plus
    (hgrid.plus
    (hamp.plus
    (hcenter.plus
    (hshape.plus
    (((hcenter.plus hgrid).plus (Poly.const 1)).plus
    (((hshape.plus hgrid).plus (Poly.const 1)).plus
    (Poly.const 0))))))))))))))))))

theorem post_poly {n p B M H R J : ℕ → ℕ}
    (hn : Poly n) (hp : Poly p) (hb : Poly B) (hm : Poly M)
    (hh : Poly H) (hr : Poly R) (hj : Poly J) :
    Poly (fun t => (postPorts (n t) (p t) (B t) (M t) (H t) (R t) (J t)).sum) := by
  simp only [postPorts,List.sum_cons,List.sum_nil]
  have hres := (hb.plus (hn.times ((hr.plus hb).plus (Poly.const 1)))).plus (Poly.const 1)
  exact (hm.plus
    ((hm.plus hm).plus
    (((hm.plus hm).plus hm).plus
    (((hm.plus ((hm.plus hm).plus hm)).plus (Poly.const 1)).plus
    (hh.plus
    ((hn.times ((hh.plus hm).plus (Poly.const 1))).plus
    (((hn.times ((hh.plus hm).plus (Poly.const 1))).plus hm).plus
    (hr.plus
    (((hr.plus (Poly.const 1)).plus hh).plus
    ((((hr.plus (Poly.const 1)).plus hh).plus hh).plus
    (((hr.plus (((hr.plus (Poly.const 1)).plus hh).plus hh)).plus (Poly.const 1)).plus
    (hj.plus
    ((hp.times ((hj.plus hj).plus (Poly.const 1))).plus
    ((hp.times ((hres.plus hres).plus (Poly.const 1))).plus
    (Poly.const 0)))))))))))))))

theorem width_poly {n p B E A : ℕ → ℕ}
    (hn : Poly n) (hp : Poly p) (hb : Poly B) (he : Poly E) (ha : Poly A) :
    Poly (fun t => widthFor (n t) (p t) (B t) (E t) (A t)) := by
  have hx : Poly (fun t => faceWidth (n t) (B t)) :=
    (hb.plus (hn.times (hb.plus (.const 1)))).plus (.const 1)
  have hu := ((hp.plus ((hn.plus hb).times (Poly.const 2))).plus he).plus (Poly.const 1)
  have ht : Poly (fun t => limit (n t) (p t) (B t) (E t)) := by
    simp only [limit,iterationBudget,sq]
    exact ((Poly.const 8192).times (hn.times hn)).times
      ((hn.plus ((Poly.const 2).times hu)).plus (Poly.const 3))
  have hs : Poly (fun t => startBits (n t) (p t) (B t) (E t)) :=
    ((Poly.const 17).plus ((Poly.const 4).times hn)).plus ((Poly.const 2).times ht)
  have hres := (hx.plus (hn.times ((hs.plus hx).plus (Poly.const 1)))).plus (Poly.const 1)
  have hg : Poly (fun t => cutBits (n t) (p t) (faceWidth (n t) (B t))
      (startBits (n t) (p t) (B t) (E t))) :=
    hp.times ((((Poly.const 1).plus hres).plus hx).plus (Poly.const 1))
  have hc := (hb.times hp).times hn
  have hminor := ((hn.times hn).plus ((hb.plus hc).times hn)).plus (hc.times hn)
  have hm : Poly (fun t => pivotBits (n t) (p t) (B t)) := (hminor.plus hminor).plus hb
  have hh : Poly (fun t => eliminationBits (n t) (p t) (B t)) :=
    hn.times ((hm.plus (hm.times hn)).plus hn)
  have hr : Poly (fun t => reductionBits (n t) (p t) (B t) (startBits (n t) (p t) (B t) (E t))) :=
    (hs.plus (hs.times hn)).plus (hn.times (hh.plus (.const 2)))
  have hj : Poly (fun t => scanBits (n t) (B t)
      (reductionBits (n t) (p t) (B t) (startBits (n t) (p t) (B t) (E t)))) :=
    ((hb.plus (hn.times ((hr.plus hb).plus (Poly.const 1)))).plus (Poly.const 1)).plus (hn.times ((hr.plus hb).plus (Poly.const 2)))
  simp only [widthFor,ports,List.sum_append]
  exact (((setup_poly hn hp hb he ha hx).plus (pass_poly hn hp hx ht hs hg)).plus
    (post_poly hn hp hb hm hh hr hj)).plus (.const 1)

def atPort (n p B E A : ℕ) (o : Op) : Prop := ∃ m ∈ ports n p B E A, legal (m+1) o

/-- A bit-cost transfer with no arbitrary polynomial or width bound in the
hypotheses. Each call must fit one of the solver's reported widths. -/
theorem port_transfer {n p B E A : ℕ → ℕ}
    (hn : Poly n) (hp : Poly p) (hb : Poly B) (he : Poly E) (ha : Poly A) :
    ∃ q, Poly q ∧ ∀ t r : ℕ, ∀ calls : List Op,
      calls.length ≤ 2^r * rate (n t) (p t) (B t) (E t) →
      (∀ o ∈ calls, atPort (n t) (p t) (B t) (E t) (A t) o) →
      let w := widthFor (n t) (p t) (B t) (E t) (A t)
      outputs w calls = calls.map reference ∧ gateBill w calls ≤ 2^r * q t := by
  obtain ⟨q,hq,h⟩ := bit_transfer hn hp hb he (width_poly hn hp hb he ha)
  refine ⟨q,hq,?_⟩
  intro t r calls len hw
  apply h t r calls len
  intro o ho
  obtain ⟨m,hm,hmo⟩ := hw o ho
  exact legal_mono (Nat.succ_le_succ (width_mem hm)) o hmo

end Atlas.Discrepancy.BitCost
