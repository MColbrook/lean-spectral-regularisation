module

public import SpectralRegularisation.Implementation.RootSeedKrylovKernelWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedMonicTableMachine
open DeterministicSpectralRegularisation

/-- Raw n0,E15,P16. Negate n complex input words and append the complex value 1. -/
def monicProgram : Program := [
  .literal 2 0 1,
  .indexLiteral 1 0 2,
  .indexLiteral 2 1 3,
  .indexLiteral 3 2 4,
  .indexLiteral 4 0 5,
  .indexAdd 17 15 4 6,
  .indexAdd 18 16 4 7,
  .indexBranchLT 1 0 8 20,
  .read 0 17 9,
  .indexAdd 19 17 2 10,
  .read 1 19 11,
  .sub 3 2 0 12,
  .sub 4 2 1 13,
  .write 18 3 14,
  .indexAdd 19 18 2 15,
  .write 19 4 16,
  .indexAdd 17 17 3 17,
  .indexAdd 18 18 3 18,
  .indexAdd 1 1 2 19,
  .copy 0 0 7,
  .literal 3 1 21,
  .write 18 3 22,
  .literal 4 0 23,
  .indexAdd 19 18 2 24,
  .write 19 4 25,
  .halt]

def writePair (memory : ℕ → ℝ) (address : ℕ) (z : ℂ) : ℕ → ℝ :=
  Function.update (Function.update memory address z.re) (address+1) z.im

def setupState (s : MachineState) : MachineState :=
  let r:=Function.update s.registers 2 0
  let i:=Function.update s.indices 1 0
  let i:=Function.update i 2 1
  let i:=Function.update i 3 2
  let i:=Function.update i 4 0
  let i:=Function.update i 17 (s.indices 15)
  let i:=Function.update i 18 (s.indices 16)
  {s with pc:=7,registers:=r,indices:=i}

def nextState (initial s : MachineState) (j : ℕ) : MachineState :=
  let z:=NLAPolynomialDegree.readComplex s.memory (initial.indices 15) j
  let r:=Function.update s.registers 0 z.re
  let r:=Function.update r 1 z.im
  let r:=Function.update r 3 (-z.re)
  let r:=Function.update r 4 (-z.im)
  let i:=Function.update s.indices 19 (initial.indices 16+2*j+1)
  let i:=Function.update i 17 (initial.indices 15+2*j+2)
  let i:=Function.update i 18 (initial.indices 16+2*j+2)
  let i:=Function.update i 1 (j+1)
  {s with pc:=7,registers:=r,indices:=i,memory:=writePair s.memory (initial.indices 16+2*j) (-z)}

def exitState (initial s : MachineState) : MachineState :=
  let r:=Function.update (Function.update s.registers 3 1) 4 0
  let i:=Function.update s.indices 19 (initial.indices 16+2*initial.indices 0+1)
  {s with pc:=25,registers:=r,indices:=i,memory:=writePair s.memory (initial.indices 16+2*initial.indices 0) 1}

structure LoopData (initial s : MachineState) (j : ℕ) : Prop where
  pc : s.pc=7
  count : s.indices 0=initial.indices 0
  source : s.indices 15=initial.indices 15
  target : s.indices 16=initial.indices 16
  counter : s.indices 1=j
  one : s.indices 2=1
  two : s.indices 3=2
  readPointer : s.indices 17=initial.indices 15+2*j
  writePointer : s.indices 18=initial.indices 16+2*j
  zero : s.registers 2=0
  words : ∀i < j, NLAPolynomialDegree.readComplex s.memory (initial.indices 16) i=
    -NLAPolynomialDegree.readComplex initial.memory (initial.indices 15) i
  outside : NLARootSeedKrylovMachine.SpanFrame initial s (initial.indices 16) j
  indices : ∀i, 20 ≤ i → s.indices i=initial.indices i
  reals : ∀r, 5 ≤ r → s.registers r=initial.registers r

end NLARootSeedMonicTableMachine
end
