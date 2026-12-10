module

public import SpectralRegularisation.Implementation.DiscriminantPadMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLADiscriminantPadFinish
open DeterministicSpectralRegularisation NLANaturalIndexCode NLADiscriminantPhaseLayout
open NLADiscriminantPadProgram

def restored (layout : Layout) (s : MachineState) : MachineState :=
  {s with pc:=layout.size+53,indices:=Function.update s.indices 16 (s.indices 34586+s.indices 34580)}

def finishState (layout : Layout) (s : MachineState) : MachineState := run finishAssignments (restored layout s)

theorem restore_execute (layout : Layout) (s : MachineState)
    (hf : (paddedKernel layout)[s.pc]?=some (paddingStop layout)) :
    execute (paddedKernel layout) 1 s=some (restored layout s) := by
  simp [execute,step,hf,paddingStop,restored]

theorem finish_execute (layout : Layout) (s : MachineState)
    (hf : (paddedKernel layout)[s.pc]?=some (paddingStop layout)) :
    execute (paddedKernel layout) 5 s=some (finishState layout s) ∧ Halted (paddedKernel layout) (finishState layout s) := by
  obtain ⟨he,hs⟩:=program_in_caller (beforeFinish layout) [] .halt finishAssignments (restored layout s)
    (by simp only [restored,beforeFinish_length])
  rw [←as_finish_embed] at he hs
  constructor
  · change execute (paddedKernel layout) (1+4) s=some (finishState layout s)
    rw [execute_add,restore_execute layout s hf,Option.bind_some]
    exact he
  · exact hs

theorem finish_pc (layout : Layout) (s : MachineState) : (finishState layout s).pc=layout.size+57 := by
  simp [finishState,run_pc,finishAssignments,restored]

theorem finish_fields (layout : Layout) (P F : ℕ) (s : MachineState)
    (hP : s.indices 34583=P) (hF : s.indices 34586=F) (hZero : s.indices 34580=0) :
    (finishState layout s).indices 0=P ∧ (finishState layout s).indices 16=F ∧
      (finishState layout s).indices 17=F+2*P := by
  simp [finishState,run,finishAssignments,applyAssignment,destination,value,restored,hP,hF,hZero,Nat.mul_comm]

theorem finish_memory (layout : Layout) (s : MachineState) : (finishState layout s).memory=s.memory := run_memory _ _

theorem finish_registers (layout : Layout) (s : MachineState) : (finishState layout s).registers=s.registers := run_reals _ _

theorem finish_high (layout : Layout) (s : MachineState) (i : ℕ) (hi : 34600 ≤ i) :
    (finishState layout s).indices i=s.indices i := by
  have hrun : (run finishAssignments (restored layout s)).indices i=(restored layout s).indices i := by
    apply run_index_outside
    simp [finishAssignments,destination];omega
  exact hrun.trans (by simp [restored,Function.update_of_ne (by omega : i≠16)])

end NLADiscriminantPadFinish
