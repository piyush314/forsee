import Atlas.PartitionGadget

/-! A clause column has total 8. Orient the chosen half away from the
anchor. Three true-literal counts and slack weights 1,2 reach four
exactly when at least one literal is true. -/
namespace Atlas.Discrepancy.BitModel.Pack

def unitBit (b : Bool) : ℕ := if b then 1 else 0
def truth (σ : ℕ → Bool) (l : Literal) := decide (σ l.1 = l.2)
def votes (σ : ℕ → Bool) (c : Clause) :=
  unitBit (truth σ c.1) + unitBit (truth σ c.2.1) + unitBit (truth σ c.2.2)

def select (σ : ℕ → Bool) (r : Item) : Bool :=
  if r.1 = 0 then false else if r.1 = 1 then truth σ r.2.1
  else if r.2.1.2 then decide (votes σ r.2.2 ≤ 2) else decide (votes σ r.2.2 ≠ 2)

theorem opposite_balance (p : Item → Bool) (i : ℕ) :
    balanced p (opposite i) ↔ p (varItem (i,false)) ≠ p (varItem (i,true)) := by
  simp only [balanced,countTrue,opposite,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.length_cons,List.length_nil]
  cases p (varItem (i,false)) <;> cases p (varItem (i,true)) <;> decide

theorem clause_balance (p : Item → Bool) (c : Clause) :
    balanced p (rowCheck c) ↔
      unitBit (p (varItem c.1)) + unitBit (p (varItem c.2.1)) + unitBit (p (varItem c.2.2)) +
        unitBit (p (slack c false)) + 2*unitBit (p (slack c true)) + 2*unitBit (p anchor) = 4 := by
  simp only [balanced,countTrue,rowCheck,unitBit,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.length_cons,List.length_nil]
  omega

theorem votes_bound (σ : ℕ → Bool) (c : Clause) (h : clauseSat σ c) :
    1 ≤ votes σ c ∧ votes σ c ≤ 3 := by
  simp only [votes,unitBit,truth,decide_eq_true_eq]
  unfold clauseSat literal at h
  split_ifs <;> first | omega | tauto

theorem choose_clause (σ : ℕ → Bool) (c : Clause) (h : clauseSat σ c) :
    balanced (select σ) (rowCheck c) := by
  rw [clause_balance]
  change votes σ c + unitBit (decide (votes σ c ≠ 2)) +
    2*unitBit (decide (votes σ c ≤ 2)) + 2*0 = 4
  have := votes_bound σ c h
  simp only [unitBit,decide_eq_true_eq]
  split_ifs <;> omega

theorem select_opposite (σ : ℕ → Bool) (i : ℕ) :
    balanced (select σ) (opposite i) := by
  rw [opposite_balance]
  change truth σ (i,false) ≠ truth σ (i,true)
  simp only [truth]
  cases σ i <;> simp

theorem solution (f : Formula) (h : threeSAT f) : partitionLang (toWeights f) := by
  obtain ⟨σ,hσ⟩ := h
  rw [packed_iff]
  refine ⟨select σ,fun c hc => ?_⟩
  rcases List.mem_cons.mp hc with rfl|h
  · exact select_opposite _ _
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact select_opposite _ _
  · exact select_opposite _ _
  · exact select_opposite _ _
  exact choose_clause σ a (hσ a ha)

def decode (p : Item → Bool) (i : ℕ) := decide (p (varItem (i,true)) ≠ p anchor)

theorem decode_literal (p : Item → Bool) (l : Literal) (h : balanced p (opposite l.1)) :
    literal (decode p) l ↔ p (varItem l) ≠ p anchor := by
  rw [opposite_balance] at h
  obtain ⟨i,b⟩ := l
  simp only [literal,decode] at *
  cases b <;> cases p anchor <;> cases h₀ : p (varItem (i,false)) <;>
    cases h₁ : p (varItem (i,true)) <;> simp [h₀,h₁] at *

theorem take_clause (p : Item → Bool) (c : Clause)
    (h1 : balanced p (opposite c.1.1)) (h2 : balanced p (opposite c.2.1.1))
    (h3 : balanced p (opposite c.2.2.1)) (h : balanced p (rowCheck c)) :
    clauseSat (decode p) c := by
  rw [clauseSat,decode_literal p _ h1,decode_literal p _ h2,decode_literal p _ h3]
  rw [clause_balance] at h
  by_contra! hh
  rw [hh.1,hh.2.1,hh.2.2] at h
  unfold unitBit at h
  split_ifs at h <;> omega

theorem recovered (f : Formula) (h : partitionLang (toWeights f)) : threeSAT f := by
  obtain ⟨p,hp⟩ := (packed_iff f).mp h
  refine ⟨decode p,fun c hc => ?_⟩
  have block : ∀ a ∈ [opposite c.1.1,opposite c.2.1.1,opposite c.2.2.1,rowCheck c], balanced p a :=
    fun a ha => hp a (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,hc,ha⟩))
  simp only [List.forall_mem_cons,List.forall_mem_nil] at block
  exact take_clause p c block.1 block.2.1 block.2.2.1 block.2.2.2.1

theorem weights_iff (f : Formula) : threeSAT f ↔ partitionLang (toWeights f) :=
  ⟨solution f,recovered f⟩

end Atlas.Discrepancy.BitModel.Pack
