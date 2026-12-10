module

public import SpectralRegularisation.Implementation.RootFirstIndividualCallEndpointWork
public import SpectralRegularisation.Implementation.RootFirstIndividualCallCertificateWork
public import SpectralRegularisation.Implementation.RootDirectPenaltyPublishedExecutionWork
public import SpectralRegularisation.Implementation.MemoryZeroWork

@[expose] public section

/-! Source-first proposed first-individual penalty join.
The initial nominal proxy is E=0 at the normalized seed, not Bseed-originalA.
A fresh dense E table is actually cleared before Publication6 reads it.
The coefficient uses NOMINAL u0/v0 at110010/11; the later characteristic
pencil must use ADJUSTED u/v at110014/15 and their actual coordinates.
This is the called-branch helper. Its conditional dispatcher, actual
pencil/phase/update and full iteration/Main remain separate.
Private Nat124000..124199; no new REAL bank. Reused kernels get zero credit. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPenalty
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open scoped Matrix.Norms.L2Operator

def prepareAssignments : List Assignment := [
  .literal 124090 0,.literal 124092 2,
  .add 124000 0 124090,.add 124001 1 124090,.add 124002 2 124090,
  .add 124015 15 124090,.add 124016 16 124090,
  .add 124010 31 124090,.mul 124011 0 0,.mul 124012 124011 124092,
  .add 0 124012 124090,.add 16 124010 124090]

def restoreAssignments : List Assignment := [
  .add 0 124000 124090,.add 1 124001 124090,.add 2 124002 124090,
  .add 15 124015 124090,.add 16 124016 124090,.add 31 124010 124012,
  .add 118000 124010 124090,.add 118001 110010 124090,.add 118002 110011 124090]

def prepared (s : MachineState) : MachineState :=
  run prepareAssignments {s with pc:=0}

def restored (s : MachineState) : MachineState :=
  run restoreAssignments {s with pc:=0}

def sources : List Program := [
  NLANaturalIndexCode.program prepareAssignments,NLAMemoryZero.zeroProgram,
  NLANaturalIndexCode.program restoreAssignments,NLARootDirectPenaltyPublished.program]

def size : ℕ := (sources.map List.length).sum
def program : Program := chainCode sources 0 size++[.halt]
def clock (n : ℕ) : ℕ := 26*n^2+19*n+56

structure Result (n : ℕ) (A : CMatrix n) (delta : ℝ) (seedProgram : Program)
    (p : NLARootLocalStagePotential.Parameters) (selected initial final : MachineState)
    (directionTicks : ℕ) : Prop where
  direction : NLARootFirstIndividualCall.Result n A delta seedProgram p selected initial directionTicks
  called : selected.indices 120190=1
  dimension : final.indices 0=n
  right_rank : final.indices 1=initial.indices 1
  left_rank : final.indices 2=initial.indices 2
  bits : final.indices 4500=initial.indices 4500
  reference : NLARootLiteralFirstSelection.Reference n A delta p final
  meanings : NLARootLiteralFirstSelection.SelectorMeaning initial final
  parameters : NLARootLiteralFirstSelection.ParameterWords n delta final p
  error_pointer : final.indices 118000=initial.indices 31
  column_pointer : final.indices 118001=initial.indices 110010
  row_pointer : final.indices 118002=initial.indices 110011
  frontier : final.indices 31=initial.indices 31+2*(n*n)
  zero_words : ∀ j : ℕ,j < 2*(n*n) → final.memory (initial.indices 31+j)=0
  zero_matrix : NLAMatrixMemoryRefinement.readMatrix final.memory (final.indices 118000) n=0
  coefficient : NLAExponentialWeightCoefficientProgram.coefficientInput final=0
  exact_paper_coefficient : NLAExponentialWeightCoefficientProgram.coefficientInput final=
    NLARootLocalStagePotential.coefficient p 0
      (NLARootLocalStagePotential.rowOuter
        (fun i : Fin p.n=>NLAPolynomialDegree.readComplex initial.memory (initial.indices 110010) i.val)
        (fun j : Fin p.n=>NLAPolynomialDegree.readComplex initial.memory (initial.indices 110011) j.val))
  memory : ∀ a : ℕ,a < initial.indices 31 ∨ final.indices 31 ≤ a →
    final.memory a=initial.memory a
  metadata : ∀ i : ℕ,15 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i
  high_indices : ∀ i : ℕ,90000 ≤ i → (i < 118000 ∨ 118200 ≤ i) →
    (i < 124000 ∨ 124200 ≤ i) → final.indices i=initial.indices i
  reals : ∀ i : ℕ,1 ≤ i → i≠20 → i≠21 → (i < 118000 ∨ 118200 ≤ i) →
    final.registers i=initial.registers i
  direction_words : ∀ slot : ℕ,slot∈[110010,110011,110012,110013,110014,110015] →
    final.indices slot=initial.indices slot ∧
      NLAIndividualMatrixVector.readVector n final.memory (final.indices slot)=
        NLAIndividualMatrixVector.readVector n initial.memory (initial.indices slot)
  published_trace : ∃ (penaltyInput kernel : MachineState),
    penaltyInput.indices 0=n ∧ penaltyInput.indices 118000=initial.indices 31 ∧
      penaltyInput.indices 118001=initial.indices 110010 ∧
      penaltyInput.indices 118002=initial.indices 110011 ∧
      (∀ j : ℕ,j < 2*(n*n) → penaltyInput.memory (initial.indices 31+j)=0) ∧
      execute NLARootDirectPenaltyPublished.program
        (NLARootDirectPenaltyCoefficient.ticks n+4) {penaltyInput with pc:=0}=some kernel ∧
      Halted NLARootDirectPenaltyPublished.program kernel ∧
      NLARootDirectPenaltyPublished.Result {penaltyInput with pc:=0} kernel ∧
      final.memory=kernel.memory ∧ final.indices=kernel.indices ∧ final.registers=kernel.registers

end NLARootFirstIndividualPenalty
end
