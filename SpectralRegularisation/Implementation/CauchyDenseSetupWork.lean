module

public import SpectralRegularisation.Implementation.CauchyDenseLayoutWork

@[expose] public section

namespace NLACauchyDenseSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLACauchyDenseLayout

def setupAssignments : List Assignment :=
 [.literal 50999 0,.literal 50998 2,.literal 50997 1,.literal 50996 4,
  .add 50000 0 50999,.add 50001 1 50999,.add 50002 2 50999,
  .add 50003 15 50999,.add 50004 16 50999,.add 50005 17 50999,
  .add 50006 18 50999,.add 50007 19 50999,.add 50008 20 50999,.add 50009 21 50999,
  .mul 50010 50000 50001,.mul 50011 50000 50002,.add 50012 50000 50997,
  .mul 50013 50000 50998,.mul 50014 50010 50998,.mul 50015 50011 50998,
  .add 50040 50000 50001,.add 50040 50040 50002,.add 50040 50040 50997,
  .mul 50017 50040 50998,.add 50020 50009 50017,.add 50021 50020 50014,
  .add 50022 50021 50015,.add 50023 50022 50014,.add 50024 50023 50014,
  .add 50025 50024 50015,.mul 50018 50012 50998,.add 50026 50025 50018,
  .mul 50019 50011 50996,.add 50027 50026 50019,.add 50028 50027 50015,
  .add 50029 50028 50013,.add 50030 50029 50015]

structure Cached (n w r a b U V B output base : ℕ) (s : MachineState) : Prop where
 count : s.indices 50000=n
 width : s.indices 50001=w
 rhsCount : s.indices 50002=r
 aBase : s.indices 50003=a
 bBase : s.indices 50004=b
 UBase : s.indices 50005=U
 VBase : s.indices 50006=V
 BBase : s.indices 50007=B
 outputBase : s.indices 50008=output
 base_eq : s.indices 50009=base
 uTransposed : s.indices 50020=uTranspose n w r base
 bTransposed : s.indices 50021=bTranspose n w r base
 left : s.indices 50022=leftPolynomial n w r base
 right : s.indices 50023=rightPolynomial n w r base
 rhs : s.indices 50024=rhsPolynomial n w r base
 Q : s.indices 50025=nodePolynomial n w r base
 coefficients : s.indices 50026=remainderCoefficients n w r base
 values : s.indices 50027=remainderValues n w r base
 denominators : s.indices 50028=denominatorValues n w r base
 quotients : s.indices 50029=quotientValues n w r base
 arena : s.indices 50030=stageArena n w r base
 zero : s.indices 50999=0
 one : s.indices 50997=1
 two : s.indices 50998=2

theorem setup_length : setupAssignments.length=37 := by decide

theorem setup_values (n w r a b U V B output base : ℕ) (s : MachineState)
 (h0 : s.indices 0=n) (h1 : s.indices 1=w) (h2 : s.indices 2=r)
 (ha : s.indices 15=a) (hb : s.indices 16=b) (hU : s.indices 17=U)
 (hV : s.indices 18=V) (hB : s.indices 19=B) (hOut : s.indices 20=output)
 (hBase : s.indices 21=base) : Cached n w r a b U V B output base (run setupAssignments s) := by
 constructor <;> simp [setupAssignments,run,applyAssignment,destination,value,
  h0,h1,h2,ha,hb,hU,hV,hB,hOut,hBase,uTranspose,bTranspose,leftPolynomial,
  rightPolynomial,rhsPolynomial,nodePolynomial,remainderCoefficients,remainderValues,
  denominatorValues,quotientValues,stageArena,gap,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem setup_memory (s : MachineState) : (run setupAssignments s).memory=s.memory := by
 exact run_memory setupAssignments s

theorem setup_reals (s : MachineState) : (run setupAssignments s).registers=s.registers := by
 exact run_reals setupAssignments s

end NLACauchyDenseSetup
