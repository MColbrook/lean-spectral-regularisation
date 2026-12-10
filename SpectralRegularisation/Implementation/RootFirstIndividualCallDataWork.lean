module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionEndpointWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsPublicWork

@[expose] public section

/-! Proposed source-first contract: actual first INDIVIDUAL direction call.
This reuses the complete first-selection67 and direction130 kernels.
The original first-selection Result/History stays at its own snapshot;
it is not falsely reasserted after new110xxx/121xxx scratch writes.

The actual conditional code calls individual directions only for flag1.
Flags0(return),2(batch),3(terminal) pass through. Terminal flag3 still
needs a separate actual first-score>Qterm^2 scan and targeted directions:
114015 maximizes gamma, which need not select a terminal violator.
No selected update, phase choice, matrix correction or Main is claimed.
Private Nat121000..121199 is reserved; no new REAL bank is needed.
All reused proof credit is zero and attribution is retained. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualCall
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLANaturalIndexCode
open scoped BigOperators Matrix.Norms.L2Operator

def setupAssignments : List Assignment := [
  .add 110001 120002 121090,.add 110002 120003 121090,.add 110003 114012 121090]

def headerData (s : MachineState) : MachineState :=
  {s with
    pc:=5
    indices:=Function.update (Function.update (Function.update s.indices 121090 0) 121091 1) 121092 2}

def directionInput (s : MachineState) : MachineState :=
  {run setupAssignments {headerData s with pc:=0} with pc:=0}

def callSources : List Program := [NLANaturalIndexCode.program setupAssignments,
  NLAIndividualAllocatedDirectionsProgram.individualProgram]

def callSize : ℕ := (callSources.map List.length).sum

def callProgram : Program := chainCode callSources 0 callSize++[.halt]

def stop : ℕ := 5+callProgram.length

def headerProgram : Program := [
  .indexLiteral 121090 0 1,.indexLiteral 121091 1 2,.indexLiteral 121092 2 3,
  .indexBranchLT 120190 121091 stop 4,.indexBranchLT 120190 121092 5 stop]

def program : Program := embedProgram headerProgram callProgram [.halt] .halt

def joinedSources (seedProgram : Program) : List Program := [
  NLARootLiteralFirstSelection.program seedProgram,program]

def joinedSize (seedProgram : Program) : ℕ := ((joinedSources seedProgram).map List.length).sum

def joinedProgram (seedProgram : Program) : Program :=
  chainCode (joinedSources seedProgram) 0 (joinedSize seedProgram)++[.halt]

structure Inputs (n : ℕ) (initial prepared : MachineState) : Prop where
  pc : prepared.pc=0
  dimension : prepared.indices 0=n
  memory : prepared.memory=initial.memory
  reals : prepared.registers=initial.registers
  x_pointer : prepared.indices 110001=initial.indices 120002
  w_pointer : prepared.indices 110002=initial.indices 120003
  weights_pointer : prepared.indices 110003=initial.indices 114012
  frontier : prepared.indices 31=initial.indices 31
  x_span : prepared.indices 110001+2*(n*n) ≤ prepared.indices 31
  w_span : prepared.indices 110002+2*(n*n) ≤ prepared.indices 31
  weights_span : prepared.indices 110003+n ≤ prepared.indices 31
  inverse :
    NLAMatrixMemoryRefinement.readMatrix prepared.memory (prepared.indices 110001) n*
      NLAMatrixMemoryRefinement.readMatrix prepared.memory (prepared.indices 110002) n=1 ∧
    NLAMatrixMemoryRefinement.readMatrix prepared.memory (prepared.indices 110002) n*
      NLAMatrixMemoryRefinement.readMatrix prepared.memory (prepared.indices 110001) n=1
  weights : ∀ i : Fin n,prepared.memory (prepared.indices 110003+i.val)=
    (NLAIndividualReferenceSelector.weight initial i.val:ℝ)
  nonnegative : ∀ i : Fin n,0 ≤ prepared.memory (prepared.indices 110003+i.val)

structure Result (n : ℕ) (A : CMatrix n) (delta : ℝ) (seedProgram : Program)
    (p : NLARootLocalStagePotential.Parameters) (initial final : MachineState) (ticks : ℕ) : Prop where
  first_selection : NLARootLiteralFirstSelection.Result n A delta seedProgram p initial
  dimension : final.indices 0=n
  bits : final.indices 4500=initial.indices 4500
  reference : NLARootLiteralFirstSelection.Reference n A delta p final
  meanings : NLARootLiteralFirstSelection.SelectorMeaning initial final
  parameter_words : NLARootLiteralFirstSelection.ParameterWords n delta final p
  memory_prefix : ∀ a : ℕ,a < initial.indices 31 → final.memory a=initial.memory a
  frontier_growth : initial.indices 31 ≤ final.indices 31
  frontier_bound : final.indices 31 ≤ initial.indices 31+10020*(n+1)^2
  metadata : ∀ i : ℕ,15 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i
  high_indices : ∀ i : ℕ,90000 ≤ i → (i<110000 ∨ 112000 ≤ i) →
    (i<121000 ∨ 121200 ≤ i) → final.indices i=initial.indices i
  reals : final.registers 89=initial.registers 89 ∧
    ∀ i : ℕ,113 ≤ i → i≠190 → i≠191 → final.registers i=initial.registers i
  no_call : initial.indices 120190≠1 →
    final.memory=initial.memory ∧ final.registers=initial.registers ∧ final.indices 31=initial.indices 31 ∧
      (∀ i : ℕ,(i<121000 ∨ 121200 ≤ i) → final.indices i=initial.indices i) ∧
      ticks=(if initial.indices 120190=0 then 4 else 5)
  called : initial.indices 120190=1 →
    ∃ (kernelTicks k : ℕ) (kernelFinal : MachineState),
      execute NLAIndividualAllocatedDirectionsProgram.individualProgram kernelTicks (directionInput initial)=some kernelFinal ∧
      Halted NLAIndividualAllocatedDirectionsProgram.individualProgram kernelFinal ∧
      kernelTicks ≤ 20000*(n+1)^2 ∧
      NLAIndividualAllocatedDirections.Result (directionInput initial) kernelFinal k ∧
      final.memory=kernelFinal.memory ∧ final.indices=kernelFinal.indices ∧ final.registers=kernelFinal.registers ∧
      ticks=kernelTicks+10

/- The weight words are one REAL per label, not paired complex words.
Their span is reconstructed from the actual selector trace in History.
Use the existing halted-trace uniqueness proof to identify the already
executed Selector262 result; this performs no second runtime execution. -/

end NLARootFirstIndividualCall
end
