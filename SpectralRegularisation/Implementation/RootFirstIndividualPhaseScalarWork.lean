module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseDataWork

@[expose] public section

/-! Actual three-copy input scalar preparation and four-copy publication.
The true zero coefficient is restored after the selected scalar is saved. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPhase
open DeterministicSpectralRegularisation

def realPrepared (s : MachineState) : MachineState :=
  {s with
    pc:=3
    registers:=Function.update (Function.update
      (Function.update s.registers 127020 (s.registers 20)) 127021 (s.registers 21)) 43 (s.registers 106180)}

def realFinished (s : MachineState) : MachineState :=
  {s with
    pc:=4
    registers:=Function.update (Function.update (Function.update
      (Function.update s.registers 127040 (s.registers 4)) 127041 (s.registers 5))
        20 (s.registers 127020)) 21 (s.registers 127021)}

theorem prepare_real_correct (s : MachineState) (hp : s.pc=0) :
    execute prepareRealProgram 3 s=some (realPrepared s) ∧ Halted prepareRealProgram (realPrepared s) := by
  constructor
  · simp [prepareRealProgram,realPrepared,execute,step,hp,Function.update]
  · rfl

theorem finish_real_correct (s : MachineState) (hp : s.pc=0) :
    execute finishRealProgram 4 s=some (realFinished s) ∧ Halted finishRealProgram (realFinished s) := by
  constructor
  · simp [finishRealProgram,realFinished,execute,step,hp,Function.update]
  · rfl

theorem realPrepared_values (s : MachineState) :
    (realPrepared s).registers 43=s.registers 106180 ∧
    (realPrepared s).registers 127020=s.registers 20 ∧ (realPrepared s).registers 127021=s.registers 21 := by
  simp [realPrepared,Function.update]

theorem realPrepared_frame (s : MachineState) (i : ℕ)
    (h43 : i≠43) (h20 : i≠127020) (h21 : i≠127021) :
    (realPrepared s).registers i=s.registers i := by
  simp [realPrepared,Function.update,h43,h20,h21]

theorem realPrepared_coefficient (s : MachineState) :
    NLAExponentialWeightCoefficientProgram.coefficientInput (realPrepared s)=
      NLAExponentialWeightCoefficientProgram.coefficientInput s := by
  apply Complex.ext
  · exact realPrepared_frame s 20 (by decide) (by decide) (by decide)
  · exact realPrepared_frame s 21 (by decide) (by decide) (by decide)

theorem realFinished_values (s : MachineState) :
    (realFinished s).registers 127040=s.registers 4 ∧
    (realFinished s).registers 127041=s.registers 5 ∧
    (realFinished s).registers 20=s.registers 127020 ∧
    (realFinished s).registers 21=s.registers 127021 := by
  simp [realFinished,Function.update]

theorem realFinished_frame (s : MachineState) (i : ℕ)
    (h4 : i≠127040) (h5 : i≠127041) (h20 : i≠20) (h21 : i≠21) :
    (realFinished s).registers i=s.registers i := by
  simp [realFinished,Function.update,h4,h5,h20,h21]

end NLARootFirstIndividualPhase
end
