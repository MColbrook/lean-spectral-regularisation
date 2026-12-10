module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseStateWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseScalarWork

@[expose] public section

/-! Every actual padded-discriminant and phase input port is produced
by the literal caller blocks. Coefficient and polynomial data are read
from the executed pencil output,not supplied as a new raw certificate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPhase
open DeterministicSpectralRegularisation

def ready (s : MachineState) : MachineState := realPrepared {prepared s with pc:=0}
def returned (s : MachineState) : MachineState := realFinished {finished s with pc:=0}

theorem ready_memory (s : MachineState) : (ready s).memory=s.memory := prepared_memory s

theorem ready_ports (s : MachineState) :
    NLABrentKungDiscriminantSetup.Inputs (s.indices 0) (s.indices 126150) (s.indices 126152) (s.indices 31)
      {ready s with pc:=0} ∧
    (ready s).indices 40400=s.indices 0+1 ∧ (ready s).indices 40401=s.indices 0+1 ∧
    (ready s).indices 40402=s.indices 0 ∧ (ready s).indices 40404=s.indices 126150 ∧
    (ready s).indices 40405=s.indices 126152 ∧ (ready s).indices 40406=s.indices 120004 ∧
    (ready s).indices 40500=s.indices 0 := by
  obtain ⟨_,_,_,_,_,_,hN,hP,hQ,hB,aN,aQ,aCount,aP,aQS,aNodes,aNWord⟩:=prepared_values s
  exact ⟨⟨hN,hP,hQ,hB⟩,aN,aQ,aCount,aP,aQS,aNodes,aNWord⟩

theorem ready_coefficient (s : MachineState) :
    NLAExponentialWeightCoefficientProgram.coefficientInput (ready s)=
      NLAExponentialWeightCoefficientProgram.coefficientInput s := by
  unfold ready
  rw [realPrepared_coefficient]
  apply Complex.ext
  · exact congrFun (prepared_reals s) 20
  · exact congrFun (prepared_reals s) 21

theorem ready_radius (s : MachineState) : (ready s).registers 43=s.registers 106180 :=
  (realPrepared_values {prepared s with pc:=0}).1.trans (congrFun (prepared_reals s) 106180)

theorem returned_memory_eq (s : MachineState) : (returned s).memory=s.memory := finished_memory s

end NLARootFirstIndividualPhase
end
