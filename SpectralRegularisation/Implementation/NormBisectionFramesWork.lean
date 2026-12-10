module

public import SpectralRegularisation.Implementation.NormBisectionExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLANormBisectionFrames
open DeterministicSpectralRegularisation NLANormBisectionProgram NLANormBisectionExecution

theorem program_memory (s : MachineState) : (programState s).memory=s.memory := rfl

theorem program_indices (s : MachineState) : (programState s).indices=s.indices := rfl

theorem program_pc (s : MachineState) : (programState s).pc=21 := rfl

theorem program_halted (s : MachineState) : Halted bisectionProgram (programState s) :=
  final_halted _

theorem round_high (next : ℕ) (s : MachineState) (i : ℕ) (hi : 8 ≤ i) :
    (roundState next s).registers i=s.registers i := by
  have h1 : i≠1 := by omega
  have h3 : i≠3 := by omega
  have h4 : i≠4 := by omega
  have h5 : i≠5 := by omega
  dsimp only [roundState]
  split_ifs <;> simp [h1,h3,h4,h5]

theorem initial_high (s : MachineState) (i : ℕ) (hi : 8 ≤ i) :
    (initialState s).registers i=s.registers i := by
  have h3 : i≠3 := by omega
  have h7 : i≠7 := by omega
  simp [initialState,h3,h7]

theorem final_high (s : MachineState) (i : ℕ) (hi : 8 ≤ i) :
    (finalState s).registers i=s.registers i := by
  have h2 : i≠2 := by omega
  simp [finalState,h2]

theorem program_high (s : MachineState) (i : ℕ) (hi : 8 ≤ i) :
    (programState s).registers i=s.registers i := by
  let a:=initialState s
  let b:=roundState 8 a
  let c:=roundState 14 b
  let d:=roundState 20 c
  exact (final_high d i hi).trans ((round_high 20 c i hi).trans
    ((round_high 14 b i hi).trans ((round_high 8 a i hi).trans (initial_high s i hi))))

end NLANormBisectionFrames
