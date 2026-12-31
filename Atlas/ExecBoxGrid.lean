import Atlas.ExecBoxScalar

/-! One ellipsoid update with shared arithmetic. The table of each vector
is materialized once before the next stage reads its pure values. A call to
roundGrid or approx names the corresponding verified composite opcode. -/
namespace Atlas.Discrepancy.Execution.Box
open Ellipsoid BitCost Finset Matrix
open scoped Matrix

instance zeroWire : Zero WireQ := ⟨load 0⟩

variable {I : Type} [Fintype I] [LinearOrder I]

def bundle (f : I → WireQ) : (I → ℚ) × List Op :=
  let w := table f
  (fun i => (w i).val,emit fun i => (w i).log)

def bundleM (f : I → I → WireQ) : Matrix I I ℚ × List Op :=
  let w := table (fun i => table (f i))
  (tabMatrix (fun i j => (w i j).val),emit fun i => emit fun j => (w i j).log)

def deltaWire (n : ℕ) := div (load 1) (mul (load 256) (load n))
def gridWire (n k : ℕ) (t : ℚ) :=
  div (square (load t)) (mul (load n) (powTwo k))
def scaleWire (t : ℚ) := add (load 1) (mul (load 16) (square (load t)))

def dotWire (a b : I → ℚ) :=
  sumQ fun i => mul (load (a i)) (load (b i))

def centerWire (h t c v : ℚ) :=
  project (load h) (sub (load c) (mul (load t) (load v)))
def shapeWire (h t a q u v : ℚ) :=
  project (load h) (sub (mul (load a) (load q)) (mul (load t) (mul (load u) (load v))))

def advanceRun (k : ℕ) (s : State I) (g : I → ℚ) : State I × List Op :=
  let n := Fintype.card I
  let t := deltaWire n
  let h := gridWire n k t.val
  let w := bundle fun i => dotWire (s.matrix i) g
  let r := inverse (upper (dotWire g w.1))
  let v := bundle fun i => mul (load r.val) (load (w.1 i))
  let a := scaleWire t.val
  let c := bundle fun i => centerWire h.val t.val (s.center i) (v.1 i)
  let m := bundleM fun i j => shapeWire h.val t.val a.val (s.matrix i j) (v.1 i) (v.1 j)
  (⟨c.1,m.1⟩,t.log ++ h.log ++ w.2 ++ r.log ++ v.2 ++ a.log ++ c.2 ++ m.2)

theorem dot_val (a b : I → ℚ) : (dotWire a b).val = a ⬝ᵥ b := by
  simp only [dotWire,sum_val,mul,load,dotProduct]

theorem advance_run_value (k : ℕ) (s : State I) (g : I → ℚ) :
    (advanceRun k s g).1 = advanceGrid k s g := by
  simp only [advanceRun,bundle,bundleM,table_eq,advanceGrid,dot_val,centerWire,shapeWire,
    gridWire,deltaWire,scaleWire,pow_val,add,mul,sub,load,div,square,upper,inverse,project,
    delta,grid,Matrix.mulVec,Pi.smul_apply,smul_eq_mul]
  rfl

theorem bundle_len (f : I → WireQ) (c : ℕ) (h : ∀ i, (f i).log.length = c) :
    (bundle f).2.length = Fintype.card I * c := by
  simp only [bundle,table_eq]
  exact emit_len _ c h

theorem bundleM_len (f : I → I → WireQ) (c : ℕ) (h : ∀ i j, (f i j).log.length = c) :
    (bundleM f).2.length = Fintype.card I * (Fintype.card I * c) := by
  simp only [bundleM,table_eq]
  exact emit_len _ _ (fun i => emit_len _ c (h i))

theorem dot_len (a b : I → ℚ) : (dotWire a b).log.length = Fintype.card I*2 :=
  sum_len _ 1 (fun _ => rfl)

def advanceCalls (n k : ℕ) :=
  2 + (1 + (k+1) + 1) + n*(n*2) + (n*2+1+1) + n*1 + 3 + n*3 + n*(n*5)

theorem grid_len (n k : ℕ) (t : ℚ) : (gridWire n k t).log.length = 1+(k+1)+1 := by
  simp [gridWire,div,square,mul,pow_len,load]
  omega

theorem inverse_len (a b : I → ℚ) :
    (inverse (upper (dotWire a b))).log.length = Fintype.card I*2+1+1 := by
  simp only [inverse,upper,List.length_append,List.length_cons,List.length_nil,dot_len]

theorem advance_run_len (k : ℕ) (s : State I) (g : I → ℚ) :
    (advanceRun k s g).2.length = advanceCalls (Fintype.card I) k := by
  simp only [advanceRun,List.length_append,grid_len,inverse_len,advanceCalls]
  rw [bundle_len _ _ (fun _ => dot_len _ _),bundle_len _ 1 (fun _ => rfl),
    bundle_len _ 3 (fun _ => rfl),bundleM_len _ 5 (fun _ _ => rfl)]
  rfl

theorem bundle_safe (f : I → WireQ) (W : ℕ) (h : ∀ i, Ready W (f i)) :
    (∀ i, sized W ((bundle f).1 i)) ∧ SizedLog W (bundle f).2 := by
  simp only [bundle,table_eq]
  exact ⟨fun i => (h i).1,emit_safe _ fun i => (h i).2⟩

theorem bundleM_safe (f : I → I → WireQ) (W : ℕ) (h : ∀ i j, Ready W (f i j)) :
    SizedLog W (bundleM f).2 := by
  simp only [bundleM,table_eq]
  exact emit_safe _ fun i => emit_safe _ fun j => (h i j).2

theorem dot_ready {S G : ℕ} {a b : I → ℚ} (ha : ∀ i, sized S (a i)) (hb : ∀ i, sized G (b i)) :
    Ready (Fintype.card I * (S+G+1)) (dotWire a b) :=
  sum_ready _ fun i => (load_ready (ha i)).mul (load_ready (hb i))

theorem delta_ready (n : ℕ) : Ready (deltaBits n) (deltaWire n) := by
  have h : sized 8 256 := by unfold sized;decide
  simpa only [deltaBits,Nat.zero_add] using (load_ready size_one).div ((load_ready h).mul (load_ready
    (size_nat (Nat.lt_two_pow_self (n:=n)).le)))

theorem grid_ready (n k T : ℕ) (hk : k ≤ T) (t : ℚ) (ht : sized (deltaBits n) t) :
    Ready (gridBits n T) (gridWire n k t) :=
  (load_ready ht).square.div ((load_ready (size_nat (Nat.lt_two_pow_self (n:=n)).le)).mul
    ((pow_ready k).raise hk))

theorem SizedLog.grow {s t : ℕ} {u v : List Op} (a : SizedLog s u) (b : SizedLog t v) :
    SizedLog (s+t) (u ++ v) :=
  (a.raise (Nat.le_add_right _ _)).cat (b.raise (Nat.le_add_left _ _))

def headSize (n : ℕ) := 0+(4+(deltaBits n+deltaBits n))+1
def outSize (m g : ℕ) := m+g+1+g

def advanceSize (n T S G : ℕ) :=
  let H := gridBits n T
  deltaBits n + H + actionBits n S G + rootBits n S G + scaledStepBits n S G +
    headSize n + outSize (centerBits n S G) H + outSize (shapeBits n S G) H

theorem advance_safe (k T S G : ℕ) (s : State I) (g : I → ℚ)
    (hk : k ≤ T) (hc : ∀ i, sized S (s.center i)) (hm : ∀ i j, sized S (s.matrix i j))
    (hg : ∀ i, sized G (g i)) :
    SizedLog (advanceSize (Fintype.card I) T S G) (advanceRun k s g).2 := by
  let n := Fintype.card I
  let t := deltaWire n
  let h := gridWire n k t.val
  let w := bundle fun i => dotWire (s.matrix i) g
  let r := inverse (upper (dotWire g w.1))
  let v := bundle fun i => mul (load r.val) (load (w.1 i))
  let a := scaleWire t.val
  have ht : Ready (deltaBits n) t := delta_ready n
  have hh : Ready (gridBits n T) h := grid_ready n k T hk t.val ht.1
  have hw : (∀ i, sized (actionBits n S G) (w.1 i)) ∧ SizedLog (actionBits n S G) w.2 :=
    bundle_safe _ _ fun i => dot_ready (hm i) hg
  have hr : Ready (rootBits n S G) r := (dot_ready hg hw.1).upper.inverse
  have hv : (∀ i, sized (scaledStepBits n S G) (v.1 i)) ∧ SizedLog (scaledStepBits n S G) v.2 :=
    bundle_safe _ _ fun i => (load_ready hr.1).mul (load_ready (hw.1 i))
  have ha : Ready (headSize n) a :=
    (load_ready size_one).add ((load_ready size_sixteen).mul (load_ready ht.1).square)
  have hC := (bundle_safe (fun i => centerWire h.val t.val (s.center i) (v.1 i))
    (outSize (centerBits n S G) (gridBits n T))
    (fun i => (load_ready hh.1).project ((load_ready (hc i)).sub
       ((load_ready ht.1).mul (load_ready (hv.1 i)))))).2
  have hM := bundleM_safe (fun i j => shapeWire h.val t.val a.val (s.matrix i j) (v.1 i) (v.1 j))
    (outSize (shapeBits n S G) (gridBits n T))
    (fun i j => (load_ready hh.1).project (((load_ready ha.1).mul (load_ready (hm i j))).sub
       ((load_ready ht.1).mul ((load_ready (hv.1 i)).mul (load_ready (hv.1 j))))))
  exact ((((((ht.2.grow hh.2).grow hw.2).grow hr.2).grow hv.2).grow ha.2).grow hC).grow hM

end Atlas.Discrepancy.Execution.Box
