import Atlas.BitCostTransfer

/-!
Run from the project directory with `lake env lean BitCostDemo.lean`.
Tests run the Boolean networks, the independent arithmetic reference, and
the static price functions. The universal correctness proof is scalar_spec.
-/
open Atlas.Discrepancy.BitCost

namespace BitCostDemo

def checkOne (w : ℕ) (o : Op) : Bool :=
  let r := evaluate w o
  r.out == reference o && r.gates == gateCount w o

def small (x y : ℕ) : List Op :=
  [.natAdd x y, .natSub x y, .natMul x y, .natLe x y, .natGcd x y,
   .natRoot x, .natLog x] ++ if y = 0 then [] else [.natDiv x y]

/-- Every pair of 4-bit inputs, skipping the undefined natural division opcode. -/
def exhaustive : Bool := (List.range 16).all fun x =>
  (List.range 16).all fun y => (small x y).all (checkOne 4)

def sample : List Op :=
  [.plus (2/3) (-7/12), .minus (-1/2) (1/2), .times (-1/2) (-4/5),
   .quot (2/3) (-14/15), .minimum (4/5) (-1/2), .less (-2/3) (-1/3),
   .le (2/3) (2/3), .same (1/3) (2/6), .negate 0, .absolute (-7/9),
   .reciprocal (-4/5), .floor (-7/3), .ceil (-7/3), .ceilNat (-7/3),
   .approx (5/7), .roundGrid (1/3) (-3/7)] ++ small 15 6

def edge : List Op :=
  [.quot 3 0, .reciprocal 0, .plus (-4/5) (4/5), .times 0 (-3),
   .floor (-2), .ceil 2, .ceilNat (3/2), .approx 0, .roundGrid 0 (-3),
   .natGcd 0 0, .natLog 0, .natRoot 0]

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
#guard exhaustive
#guard sample.length == 24
#guard (sample ++ edge).all (checkOne 4)
#eval (evaluate 4 (.roundGrid (1/3) (-3/7))).out
#eval gateBill 4 sample
#eval allowance 4

end BitCostDemo
