import Atlas.CutHardSimple

/-! A maximum cut on the constructed graph must cut every variable
pair and attain the local cap in each clause. The local cap of eight
forces both triangles to be nonmonochromatic. -/
namespace Atlas.Discrepancy.BitModel.Cut

abbrev Coloring := ℕ → Bool

def diffBit (u v : Bool) : ℕ := if u = v then 0 else 1
def edgeValue (β : Coloring) (e : EdgeCode) := diffBit (β e.1) (β e.2)
def score (β : Coloring) (es : List EdgeCode) := (es.map (edgeValue β)).sum

def aligned (β : Coloring) : Coloring := fun i => !(β i == β 0)

theorem aligned_zero (β : Coloring) : aligned β 0 = false := by simp [aligned]

theorem score_aligned (β : Coloring) (es : List EdgeCode) :
    score (aligned β) es = score β es := by
  have h : edgeValue (aligned β) = edgeValue β := by
    funext e
    unfold edgeValue aligned
    cases β e.1 <;> cases β e.2 <;> cases β 0 <;> rfl
  rw [score,h]
  rfl

theorem score_vector {g : GraphData} (h : SimpleCode g) (β : Coloring) :
    score β (edgesOf g) = cutSize (fromV h) (toV h) (fun i => β i.val) := by
  rw [← edges_sum h,score]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  obtain ⟨a,b⟩ := h.2 e he
  simp [edgeValue,diffBit,crossed,List.getElem?_ofFn,b,a.trans b]

theorem cut_iff (f : Formula) :
    cutLang (build f) ↔ ∃ β : Coloring, β 0 = false ∧ target f ≤ score β (cutEdges f) := by
  rw [cutLang,small_build,eq_self,true_and]
  constructor
  · rintro ⟨h,b,hb⟩
    let β : Coloring := fun i => if hi : i < graphDim (build f) then b ⟨i,hi⟩ else false
    refine ⟨aligned β,aligned_zero β,?_⟩
    rw [score_aligned]
    change target f ≤ score β (edgesOf (build f))
    rw [score_vector h,show (fun i : Fin (graphDim (build f)) => β i.val) = b by
      funext i; simp [β,i.isLt]]
    exact hb
  · rintro ⟨β,_,hc⟩
    refine ⟨simple_build _,fun i => β i.val,?_⟩
    rw [← score_vector (simple_build f) β]
    exact hc

def triScore (u v w : Bool) := diffBit u v + diffBit u w + diffBit v w

def pay (u v w a b c x y : Bool) :=
  diffBit u a + diffBit v b + diffBit w c + diffBit x y +
    triScore a b x + triScore false c y

theorem tri_bound (a b c : Bool) : triScore a b c ≤ 2 := by
  cases a <;> cases b <;> cases c <;> decide

theorem single_bound (a b : Bool) : diffBit a b ≤ 1 := by
  cases a <;> cases b <;> decide

theorem pay_bound (u v w a b c x y : Bool) : pay u v w a b c x y ≤ 8 := by
  unfold pay
  have h₁ := tri_bound a b x
  have h₂ := tri_bound false c y
  have ha := single_bound u a
  have hb := single_bound v b
  have hc := single_bound w c
  have hd := single_bound x y
  omega

theorem pay_yes (a b c : Bool) (h : a = true ∨ b = true ∨ c = true) :
    pay (!a) (!b) (!c) a b c (!(a || b)) (a || b) = 8 := by
  cases a <;> cases b <;> cases c <;> first | decide | simp at h

theorem pay_only_if (u v w a b c x y : Bool) (h : pay (!u) (!v) (!w) a b c x y = 8) :
    u = true ∨ v = true ∨ w = true := by
  by_contra! bad
  obtain ⟨hu,hv,hw⟩ := bad
  simp only [Bool.not_eq_true] at hu hv hw
  subst u v w
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> contradiction

theorem block_score {β : Coloring} (hz : β 0 = false) (xs : List ℕ) (z : Clause × ℕ) :
    let r := origin xs z.2
    score β (block xs z) =
      pay (β (opposite xs z.1.1)) (β (opposite xs z.1.2.1)) (β (opposite xs z.1.2.2))
        (β r) (β (r+1)) (β (r+2)) (β (r+3)) (β (r+4)) := by
  intro r
  simp only [score,block,triangles,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
    edgeValue,hz,pay,triScore,r]
  omega

theorem block_bound {β : Coloring} (hz : β 0 = false) (xs : List ℕ) (z : Clause × ℕ) :
    score β (block xs z) ≤ 8 := by
  rw [block_score hz]
  exact pay_bound _ _ _ _ _ _ _ _

theorem saturation {T : Type} (l : List T) (v : T → ℕ) (k : ℕ)
    (hv : ∀ i, v i ≤ k) :
    (l.map v).sum ≤ k*l.length ∧
      ((l.map v).sum = k*l.length ↔ ∀ i ∈ l, v i = k) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,
      List.forall_mem_cons]
    have h := hv a
    constructor
    · omega
    rw [← ih.2]
    omega

theorem split_score (β : Coloring) (f : Formula) :
    score β (cutEdges f) =
      ((List.range (occurrences f).length).map (fun i => edgeValue β (mates i))).sum +
      ((indexed f).map (fun z => score β (block (occurrences f) z))).sum := by
  have aux (l : List (Clause × ℕ)) :
      score β (l.flatMap (block (occurrences f))) =
        (l.map fun z => score β (block (occurrences f) z)).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [score,List.flatMap_cons,List.map_append,List.sum_append,
        List.map_cons,List.sum_cons] at ih ⊢;rw [ih]
  rw [cutEdges,score,List.map_append,List.sum_append,links,List.map_map]
  exact congrArg (fun n => _ + n) (aux (indexed f))

theorem score_test {β : Coloring} (hz : β 0 = false) (f : Formula) :
    target f ≤ score β (cutEdges f) ↔
      (∀ i < (occurrences f).length, edgeValue β (mates i) = 1) ∧
      (∀ z ∈ indexed f, score β (block (occurrences f) z) = 8) := by
  obtain ⟨h,a⟩ := saturation (List.range (occurrences f).length)
    (fun i => edgeValue β (mates i)) 1 (fun _ => single_bound _ _)
  obtain ⟨g,b⟩ := saturation (indexed f) (fun z => score β (block (occurrences f) z))
    8 (block_bound hz _)
  simp only [List.mem_range,List.length_range,one_mul,indexed_length] at *
  rw [target,split_score,← a,← b]
  omega

end Atlas.Discrepancy.BitModel.Cut
