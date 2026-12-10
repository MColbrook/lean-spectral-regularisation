module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseDataWork

@[expose] public section

/-! Literal wrapper counts and fixed-program endpoint. The caller is
chosen before runtime data and charges all five real kernel transfers. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPhase
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLAExternalUniformMatrixBackend

theorem assignment_lengths : initialAssignments.length=40 ∧ finishAssignments.length=27 ∧
    prepareRealProgram.length=4 ∧ finishRealProgram.length=5 ∧
    (∀ backend : UniformBackend,(sources backend).length=5) := by
  exact ⟨by decide,by decide,by decide,by decide,fun _=>rfl⟩

theorem program_halted (backend : UniformBackend) (s : MachineState) (hp : s.pc=size backend) :
    Halted (program backend) s := by
  have h:=instruction_at_prefix (chainCode (sources backend) 0 (size backend)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,program,hp,size] using h

theorem wrapper_ticks (ticks : ℕ) :
    40+1+(3+1+(ticks+1+(27+1+(4+1+0))))=ticks+79 := by omega

theorem first_coefficient (p : NLARootLocalStagePotential.Parameters) (s : MachineState) :
    NLARootLocalStagePotential.coefficient p (point p s).E (nominal p s)=0 := by
  simp [NLARootLocalStagePotential.coefficient,point]

theorem zero_budget : NLADyadicWeightBudget.coordinateBudget 0=1 := by
  simp [NLADyadicWeightBudget.coordinateBudget]

end NLARootFirstIndividualPhase
end
