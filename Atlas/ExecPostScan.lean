import Atlas.ExecPostReduce

/-! Cached binary completion. Each residual starts at the bias, directly
realizing the 2np bound. Tests of both endpoints include all products,
partial sums, and the final comparison. A scan continues with the winning
residual so prior arithmetic is never re-evaluated. -/
namespace Atlas.Discrepancy.Execution.Post
open Ellipsoid BitCost Finset
variable {I P : Type*} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]
variable {B S G w : ℕ}

structure Entry where
  value : ℚ
  calls : List Op

instance entryZero : Zero Entry := ⟨⟨0,[]⟩⟩

def fill (f : P → Entry) : (P → ℚ) × List Op :=
  let rows := table f
  (fun j => (rows j).value,(enumeration P).flatMap (fun j => (rows j).calls))

theorem fill_eq (f : P → Entry) : (fill f).1 = fun j => (f j).value := by
  simp only [fill,table_eq]

theorem fill_len (f : P → Entry) {c : ℕ} (h : ∀ j, (f j).calls.length ≤ c) :
    (fill f).2.length ≤ Fintype.card P * c := by
  simp only [fill,table_eq]
  rw [← enum_length]
  exact expansion_bound h

theorem fill_legal (f : P → Entry) (h : ∀ j, Within w (f j).calls) : Within w (fill f).2 := by
  simp only [fill,table_eq]
  exact within_expand h

def seeded (x y : I → ℚ) (b : ℚ) : List I → Entry
  | [] => ⟨b,[]⟩
  | i::s =>
    let z := seeded x y b s
    let v := x i * y i
    ⟨v + z.value,z.calls ++ [.times (x i) (y i),.plus v z.value]⟩

omit [Fintype I] [LinearOrder I] in
theorem seeded_spec (x y : I → ℚ) (b : ℚ) (s : List I) :
    (seeded x y b s).value = b + (s.map fun i => x i*y i).sum ∧
    (seeded x y b s).calls.length = 2*s.length := by
  induction s with
  | nil => simp [seeded]
  | cons i s ih =>
    simp only [seeded,ih.1,List.map_cons,List.sum_cons,List.length_append,ih.2,
      List.length_cons,List.length_nil]
    exact ⟨by ring,by omega⟩

omit [Fintype I] [LinearOrder I] in
theorem seeded_safe {x y : I → ℚ} {b : ℚ} (hx : ∀ i, sized S (x i))
    (hy : ∀ i, sized B (y i)) (hb : sized B b) (s : List I) :
    sized (B+s.length*(S+B+1)) (seeded x y b s).value ∧
    (∀ m, B+s.length*(S+B+1) ≤ m → Within m (seeded x y b s).calls) := by
  induction s with
  | nil => simp only [seeded,List.length_nil,zero_mul,add_zero];exact ⟨hb,fun _ _ => within_nil⟩
  | cons i s ih =>
    rw [List.length_cons,Nat.succ_mul,seeded]
    dsimp only
    have h := size_mul (hx i) (hy i)
    refine ⟨sized_mono (by omega) (size_add h ih.1), fun m hm =>
      (ih.2 m (by omega)).append ?_⟩
    simp only [within_cons,legal,within_nil,and_true]
    exact ⟨⟨fits_of (hx i) (by omega),fits_of (hy i) (by omega)⟩,
      fits_of h (by omega),fits_of ih.1 (by omega)⟩

def residualRun (D : Data I P) (y : I → ℚ) :=
  fill fun j => seeded y (fun i => D.rows i j) (D.bias j) (enumeration I)

theorem residual_eq (D : Data I P) (y : I → ℚ) : (residualRun D y).1 = residualQ D y := by
  funext j
  rw [residualRun,fill_eq]
  simp only [(seeded_spec _ _ _ _).1,residualQ,enumeration]
  rw [←List.sum_toFinset _ (sort_nodup _ _),sort_toFinset]

theorem residual_len (D : Data I P) (y : I → ℚ) :
    (residualRun D y).2.length ≤ 2*Fintype.card I*Fintype.card P := by
  rw [mul_comm]
  apply fill_len
  intro j
  rw [(seeded_spec _ _ _ _).2,enum_length]

theorem residual_legal {D : Data I P} {y : I → ℚ}
    (hd : encoded B D) (hy : ∀ i, sized S (y i))
    (hw : residualBits (Fintype.card I) B S ≤ w) : Within w (residualRun D y).2 := by
  apply fill_legal
  intro j
  apply (seeded_safe hy (fun i => hd.1 i j) (hd.2 j) _).2
  rw [enum_length]
  unfold residualBits at hw
  omega

def trialRun (g v : P → ℚ) (t b : ℚ) :=
  fill fun j =>
    let u := b-t
    let z := u * v j
    ⟨g j+z,[.minus b t,.times u (v j),.plus (g j) z]⟩

theorem trial_eq (g v : P → ℚ) (t b : ℚ) : (trialRun g v t b).1 = trialQ g v t b := by
  simp only [trialRun,fill_eq,trialQ,table_eq]

theorem trial_len (g v : P → ℚ) (t b : ℚ) :
    (trialRun g v t b).2.length ≤ Fintype.card P * 3 :=
  fill_len _ (fun _ => le_rfl)

theorem trial_legal {g v : P → ℚ} {t b : ℚ} (hg : ∀ j, sized G (g j))
    (hv : ∀ j, sized B (v j)) (ht : sized S t) (hb : sized 0 b)
    (hw : S+1+B+G ≤ w) : Within w (trialRun g v t b).2 := by
  have hu := size_sub hb ht
  refine fill_legal _ fun j => ?_
  have hz := size_mul hu (hv j)
  simp only [within_cons,within_nil,and_true,legal]
  exact ⟨⟨fits_of hb (by omega),fits_of ht (by omega)⟩,
    ⟨fits_of hu (by omega),fits_of (hv j) (by omega)⟩,
    fits_of (hg j) (by omega),fits_of hz (by omega)⟩

def testRun (g v : P → ℚ) (t : ℚ) : ((P → ℚ) × (P → ℚ) × ℚ × ℚ) × List Op :=
  let l := trialRun g v t 0
  let u := trialRun g v t 1
  let a := innerRun l.1 l.1
  let b := innerRun u.1 u.1
  ((l.1,u.1,a.1,b.1),l.2 ++ u.2 ++ a.2 ++ b.2 ++ [.le a.1 b.1])

theorem test_eq (g v : P → ℚ) (t : ℚ) :
    let l := trialQ g v t 0
    let u := trialQ g v t 1
    (testRun g v t).1 = (l,u,∑ j, l j ^ 2,∑ j, u j ^ 2) := by
  simp only [testRun,trial_eq,inner_eq,sq]

theorem test_len (g v : P → ℚ) (t : ℚ) :
    (testRun g v t).2.length ≤ 10*Fintype.card P + 1 := by
  simp only [testRun,List.length_append,inner_len,List.length_cons,List.length_nil]
  have h := trial_len g v t 0
  have e := trial_len g v t 1
  omega

def scanCostBits (p B S G : ℕ) := S+1+B+G + p*(G+G+1)

theorem test_legal {g v : P → ℚ} {t : ℚ} (hg : ∀ j, sized G (g j))
    (hv : ∀ j, sized B (v j)) (ht : sized S t)
    (hl : ∀ j, sized G (trialQ g v t 0 j)) (hu : ∀ j, sized G (trialQ g v t 1 j))
    (hw : scanCostBits (Fintype.card P) B S G ≤ w) :
    Within w (testRun g v t).2 := by
  unfold scanCostBits at hw
  have h := trial_legal hg hv ht (zero_size 0) (show S+1+B+G ≤ w by omega)
  have e := trial_legal hg hv ht size_one (show S+1+B+G ≤ w by omega)
  have f (y : P → ℚ) (hy : ∀ j, sized G (y j)) : fits (w+1) (innerRun y y).1 := by
    rw [inner_eq]
    exact fits_of (size_sum_all _ fun j => size_mul (hy j) (hy j)) (by omega)
  simp only [testRun,trial_eq]
  refine (((h.append e).append (inner_safe hl hl (by omega))).append
    (inner_safe hu hu (by omega))).append ?_
  simp only [within_cons,legal,within_nil,and_true]
  exact ⟨f _ hl,f _ hu⟩

def scanRun (D : Data I P) : List I → (I → ℚ) → (P → ℚ) → (I → ℚ) × List Op
  | [],x,_ => (x,[])
  | i::s,x,g =>
    let z := testRun g (D.rows i) (x i)
    let (l,u,a,b) := z.1
    let r := if a ≤ b then scanRun D s (Function.update x i 0) l
             else scanRun D s (Function.update x i 1) u
    (r.1,z.2 ++ r.2)

omit [Fintype I] in
theorem scan_run_spec (D : Data I P) (s : List I) (x : I → ℚ) (g : P → ℚ) :
    (scanRun D s x g).1 = scanQ D s x g ∧
    (scanRun D s x g).2.length ≤ s.length * (10*Fintype.card P + 1) := by
  induction s generalizing x g with
  | nil => simp [scanRun,scanQ]
  | cons i s ih =>
    have h := test_len g (D.rows i) (x i)
    rw [scanRun,scanQ,List.length_cons,Nat.succ_mul,add_comm (s.length * _)]
    simp only [test_eq,List.length_append,table_eq]
    split
    · exact ⟨(ih _ _).1,Nat.add_le_add h (ih _ _).2⟩
    · exact ⟨(ih _ _).1,Nat.add_le_add h (ih _ _).2⟩

omit [Fintype I] in
theorem safe_head {D : Data I P} {s : List I} {x : I → ℚ} {g : P → ℚ}
    (h : safeScan D S G s x g) : (∀ i, sized S (x i)) ∧ ∀ j, sized G (g j) := by
  cases s with
  | nil => exact h
  | cons _ _ => exact ⟨h.1,h.2.1⟩

omit [Fintype I] in
theorem scan_run_legal {D : Data I P} {s : List I} {x : I → ℚ} {g : P → ℚ}
    (hd : encoded B D) (h : safeScan D S G s x g)
    (hw : scanCostBits (Fintype.card P) B S G ≤ w) : Within w (scanRun D s x g).2 := by
  induction s generalizing x g with
  | nil => exact within_nil
  | cons i s ih =>
    have a := (h.2.2 0 (Or.inl rfl)).2
    have b := (h.2.2 1 (Or.inr rfl)).2
    have hc := test_legal h.2.1 (hd.1 i) (h.1 i) (safe_head a).2 (safe_head b).2 hw
    rw [scanRun]
    simp only [test_eq]
    split
    · exact hc.append (ih a)
    · exact hc.append (ih b)

end Atlas.Discrepancy.Execution.Post
