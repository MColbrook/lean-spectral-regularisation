module

public import SpectralRegularisation.Implementation.ComplexConstantFillWork
public import SpectralRegularisation.Implementation.ToomWeightedAccumulateWork
public import SpectralRegularisation.Implementation.UniformMatrixSchedulerWork

@[expose] public section

/-! Actual inverse-reversal/scale/overlap controller. Reuses the checked
constant-fill and weighted complex-array accumulator with attribution.
The bounded overlap sum is the specification, not an execution premise. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFFTOverlapDecoder
open DeterministicSpectralRegularisation NLAToomWeightedAccumulate
open NLAUniformMatrixScheduler

def headerProgram : Program := [
  .indexLiteral 65017 0 1,
  .indexLiteral 65012 1 2,
  .indexLiteral 65015 2 3,
  .indexMul 65016 65001 65015 4,
  .indexMul 65015 65016 65015 5,
  .indexSub 65011 65000 65012 6,
  .indexLiteral 65010 0 7,
  .indexMul 0 65000 65001 8,
  .indexAdd 16 65003 65017 9,
  .literal 8 0 10,
  .literal 9 0 11,
  .halt]

def scalarProgram : Program := [
  .indexToReal 0 65000 1,
  .literal 1 1 2,
  .div 8 1 0 3,
  .literal 9 0 4,
  .halt]

def loopBefore : Program := [
  .indexBranchLT 65010 65011 1 37,
  .indexBranchLT 65010 65012 2 4,
  .indexLiteral 65013 0 3,
  .copy 0 0 5,
  .indexSub 65013 65000 65010 5,
  .indexMul 65014 65013 65015 6,
  .indexAdd 16 65002 65014 7,
  .indexMul 65014 65010 65016 8,
  .indexAdd 17 65003 65014 9,
  .indexAdd 0 65016 65017 10]

def loopProgram : Program :=
  embedProgram loopBefore accumulateProgram [.halt] (.indexAdd 65010 65010 65012 0)

def decoderSources : List Program :=
  [headerProgram,NLAComplexConstantFill.fillProgram,scalarProgram,loopProgram]

def decoderProgram : Program :=
  chainCode decoderSources 0 (programSize decoderSources)++[.halt]

def reverseIndex (L q : ℕ) : ℕ := if q=0 then 0 else L-q

def partialValue (L b source : ℕ) (memory : ℕ→ℝ) (q j : ℕ) : ℂ :=
  ∑t ∈ Finset.range q,if t*b ≤ j ∧ j-t*b < 2*b then
    (L:ℂ)⁻¹*complexWord memory source (reverseIndex L t*(2*b)+(j-t*b)) else 0

structure InputData (L b source output : ℕ) (s : MachineState) : Prop where
  lengthWord : s.indices 65000=L
  blockWord : s.indices 65001=b
  sourceWord : s.indices 65002=source
  outputWord : s.indices 65003=output
  positive : 0 < L
  separation : source+4*L*b ≤ output ∨ output+2*L*b ≤ source

structure Cache (L b source output q : ℕ) (s : MachineState) : Prop where
  inputs : InputData L b source output s
  counter : s.indices 65010=q
  limitWord : s.indices 65011=L-1
  oneWord : s.indices 65012=1
  sourceStride : s.indices 65015=4*b
  outputStride : s.indices 65016=2*b
  zeroWord : s.indices 65017=0
  scalar : inputValue s=(L:ℂ)⁻¹

structure Valid (L b source output : ℕ) (initial : MachineState) (q : ℕ)
    (s : MachineState) : Prop where
  cache : Cache L b source output q s
  pc_eq : s.pc=0
  upper : q ≤ L-1
  values : ∀j,j < L*b → complexWord s.memory output j=
    partialValue L b source initial.memory q j
  memoryFrame : ∀x,x < output ∨ output+2*L*b ≤ x → s.memory x=initial.memory x
  indexFrame : ∀i,65100 ≤ i → s.indices i=initial.indices i
  realFrame : ∀r,10 ≤ r → s.registers r=initial.registers r

structure Result (L b source output : ℕ) (initial final : MachineState) : Prop where
  values : ∀j,j < L*b → complexWord final.memory output j=
    partialValue L b source initial.memory (L-1) j
  memoryFrame : ∀x,x < output ∨ output+2*L*b ≤ x → final.memory x=initial.memory x
  indexFrame : ∀i,65100 ≤ i → final.indices i=initial.indices i
  realFrame : ∀r,10 ≤ r → final.registers r=initial.registers r

theorem headerProgram_length : headerProgram.length=12 := rfl
theorem scalarProgram_length : scalarProgram.length=5 := rfl
theorem loopBefore_length : loopBefore.length=10 := rfl
theorem loopProgram_length : loopProgram.length=38 := by
  simp [loopProgram,embedProgram,loopBefore,accumulateProgram]

theorem loop_header : loopProgram[0]?=
    some (.indexBranchLT 65010 65011 1 37) := rfl

theorem loop_halt : loopProgram[37]?=some .halt := rfl

end NLARootFFTOverlapDecoder
end
