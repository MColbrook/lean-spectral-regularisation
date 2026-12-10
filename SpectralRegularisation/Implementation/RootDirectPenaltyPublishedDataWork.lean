module

public import SpectralRegularisation.Implementation.RootDirectPenaltyCoefficientExecutionWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Literal approved publisher/chain code and exact output/frame contract. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDirectPenaltyPublished
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler

def publisherProgram : Program := [.copy 20 118190 1,.copy 21 118191 2,.halt]
def sources : List Program := [NLARootDirectPenaltyCoefficient.coefficientProgram,publisherProgram]
def size : ℕ := (sources.map List.length).sum
def program : Program := chainCode sources 0 size++[.halt]

structure Result (initial final : MachineState) : Prop where
  value : NLAExponentialWeightCoefficientProgram.coefficientInput final=
    NLARootDirectPenaltyCoefficient.coefficient initial
  high_value : NLARootDirectPenaltyCoefficient.output final=
    NLARootDirectPenaltyCoefficient.coefficient initial
  memory : final.memory=initial.memory
  indices : ∀ i : ℕ,(i<118003 ∨ 118200 ≤ i) → final.indices i=initial.indices i
  registers : ∀ i : ℕ,(i<118000 ∨ 118200 ≤ i) → i≠20 → i≠21 →
    final.registers i=initial.registers i
  raw_witness : ∃ middle : MachineState,
    NLARootDirectPenaltyCoefficient.Result initial middle ∧ final.memory=middle.memory ∧
    final.indices=middle.indices ∧
    (∀ i : ℕ,i≠20 → i≠21 → final.registers i=middle.registers i)

end NLARootDirectPenaltyPublished
end
