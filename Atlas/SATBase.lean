import Atlas.ComplexityPartition
/-! Unrestricted 3-CNF inputs. A positive literal carries the Boolean true.
Repeated variables, repeated literals and empty formulas are allowed. -/
namespace Atlas.Discrepancy.BitModel

abbrev Literal := ℕ × Bool
abbrev Clause := Literal × Literal × Literal
abbrev Formula := List Clause

def literal (σ : ℕ → Bool) (l : Literal) : Prop := σ l.1 = l.2
def clauseSat (σ : ℕ → Bool) (c : Clause) : Prop :=
  literal σ c.1 ∨ literal σ c.2.1 ∨ literal σ c.2.2
def threeSAT (f : Formula) : Prop := ∃ σ : ℕ → Bool, ∀ c ∈ f, clauseSat σ c

end Atlas.Discrepancy.BitModel
