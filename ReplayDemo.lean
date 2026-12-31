import Atlas.VerifierEquivalence
/-! Read a finite certificate in reverse. First move east, then west,
then try to move west at the left boundary. -/
namespace ReplayDemo
open Atlas.Discrepancy.BitModel Atlas.Discrepancy.BitModel.Cook
open Atlas.Discrepancy.BitModel.Replay

def walker : Reader Bool Bool :=
  ⟨false,id,false,fun q a b => (q || a,!a, some b),id⟩

#guard !verify walker ([false,true],[false])
#guard verify walker ([false,true],[false,true])
#guard !verify walker ([false,false],[false,true])
#guard verify walker ([false,false],[true,false])
#guard !verify walker ([],[])
#guard (replay (assemble walker) [false,true] [false,false,true]) ==
  (true, [], [false,false])
#eval replay (assemble walker) [false,true] [false,false,true]
#eval verify walker ([false,true],[false,true])

example : Fast (verify walker) := verify_fast _
example : InNP Boundary.suffixEmpty ∧ ¬ Boundary.MachineOnCodes Boundary.suffixEmpty :=
  ⟨Boundary.suffix_np,Boundary.no_machine_on_valid_codes⟩

end ReplayDemo
