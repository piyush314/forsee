import Atlas.ExecPost

/-! Run with lake env lean PostDemo.lean. Narrow words in these small
tests are checked against the reference outputs. In general use
postWidth and post_run_gates for a guaranteed sufficient word width. -/
namespace PostDemo

open Atlas.Discrepancy.Ellipsoid Atlas.Discrepancy.Execution Atlas.Discrepancy.BitCost
variable {n p : ℕ}

def shortReport (D : Data (Fin n) (Fin p)) (x : Fin n → ℚ) :=
  let r := postRun D x
  (List.ofFn r.1,r.2.length,(r.2.map (gateCount 5)).sum,postLimit n p)

def checkTrace (D : Data (Fin n) (Fin p)) (x : Fin n → ℚ) :=
  let r := postRun D x
  List.ofFn r.1 == List.ofFn (roundQ D x) &&
  (rankRun D).1 == rankQ D &&
  r.2.length ≤ postLimit n p &&
  outputs 5 r.2 == r.2.map reference &&
  gateBill 5 r.2 == (r.2.map (gateCount 5)).sum

def repeated : Data (Fin 2) (Fin 1) := ⟨![![1],![1]],![-3/4]⟩
def identity : Data (Fin 2) (Fin 2) := ⟨![![1,0],![0,1]],![-1/2,-1/4]⟩
def signed : Data (Fin 2) (Fin 1) := ⟨![![1],![-1]],![1/2]⟩
def empty : Data (Fin 0) (Fin 0) := ⟨0,0⟩
def noCols : Data (Fin 2) (Fin 0) := ⟨0,0⟩

#eval shortReport repeated ![1/2,1/4]
#eval shortReport identity ![1/2,1/4]
#eval shortReport signed ![1/2,1/4]
#eval shortReport repeated ![1,0]
#eval shortReport noCols ![1/2,1/4]
#eval shortReport empty 0

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
#guard checkTrace repeated ![1/2,1/4]
#guard checkTrace identity ![1/2,1/4]
#guard checkTrace signed ![1/2,1/4]
#guard checkTrace repeated ![1,0]
#guard checkTrace noCols ![1/2,1/4]
#guard checkTrace empty 0
-- Squaring the quarter residual introduces denominator 16.
#guard let z := (postRun repeated ![1/2,1/4]).2
       outputs 4 z != z.map reference
#guard (postRun repeated ![1,0]).2.length < (postRun repeated ![1/2,1/4]).2.length

end PostDemo
