module

/- Attributed source port of BatchedCoreStoppedAllocationProgramWork; original pinned source SHA256 99585cd0243cf808388b6297eb0364d30aa6225828a38764a142fc84c703e46a. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedAllocationDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedAllocationProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedRootStorage NLAFFTClientBatchedCoreStoppedAllocationData

def allocationAssignments : List Assignment := [
  .literal 26300 0,.literal 26301 1,.literal 26302 2,.literal 26303 4,.literal 26304 64,
  .literal 0 1,.literal 3 1,.literal 8 1,
  .mul 26310 4 26303,.mul 26311 5 26302,.add 26312 19 26310,.add 19 26312 26311,
  .add 26320 1 26301,.add 26320 26320 2,.add 26320 26320 4,
  .add 26320 26320 5,.add 26320 26320 6,
  .add 26330 1 2,.mul 26331 26330 4,.mul 26332 26331 26302,
  .add 26333 4 26302,.mul 26334 26333 26332,.add 26335 19 26334,
  .mul 26340 26320 26320,.mul 26341 26340 26320,.mul 26342 26341 26304,
  .add 18 26335 26342,.mul 26343 2 6,.mul 26344 26343 26302,.add 20 18 26344]

def allocationProgram : Program := program allocationAssignments

theorem allocationAssignments_length : allocationAssignments.length=30 := by decide

theorem allocationProgram_length : allocationProgram.length=31 := by decide

theorem allocation_values (L : Layout) (s : MachineState) (hi : Inputs L s) :
    Inputs (allocated L) (run allocationAssignments s) := by
  constructor <;>
    simp [allocationAssignments,run,applyAssignment,destination,value,
      hi.alpha_eq,hi.beta_eq,hi.precision_eq,hi.weightCount_eq,hi.outputCount_eq,hi.shift_eq,
      hi.weights_eq,hi.left_eq,hi.right_eq,hi.buffer_eq,
      allocated,fresh,output,common,arena,dimensionCap] <;> ring

theorem allocation_high (s : MachineState) (i : ℕ) (hi : 27000 ≤ i) :
    (run allocationAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hw : ∀ a∈allocationAssignments,destination a<27000 := by
    simp [allocationAssignments,destination]
  have hd:=hw a ha
  omega

theorem allocationProgram_correct (L : Layout) (s : MachineState) (hp : s.pc=0) (hi : Inputs L s)
    (hN : 0<L.halfPrecision) (ha : L.alpha ≤ L.halfPrecision)
    (hU : L.weights+2*(L.alpha*L.weightCount) ≤ L.buffer)
    (hV : L.left+2*(L.alpha*L.halfPrecision) ≤ L.buffer)
    (hW : L.right+2*(L.beta*L.halfPrecision) ≤ L.buffer) :
    ∃ t,execute allocationProgram 30 s=some t ∧ Halted allocationProgram t ∧ t.pc=30 ∧
      Inputs (allocated L) t ∧ RootStorage (allocated L) ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,27000 ≤ i → t.indices i=s.indices i) := by
  obtain ⟨he,hh,pc⟩:=program_correct allocationAssignments s hp
  refine ⟨run allocationAssignments s,he,hh,?_,allocation_values L s hi,
    allocated_storage L hN ha hU hV hW,run_memory allocationAssignments s,run_reals allocationAssignments s,?_⟩
  · simpa only [allocationAssignments_length,hp,Nat.zero_add] using pc
  · exact allocation_high s

end NLAFFTClientBatchedCoreStoppedAllocationProgram
