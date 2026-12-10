module


public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixFrameWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def saveShift:Program:=[.copy 150300 8 1,.copy 150301 13 2,.halt]
def restoreShift:Program:=[.copy 8 150300 1,.copy 13 150301 2,.halt]
def saved (s:MachineState):MachineState:={s with pc:=2,registers:=Function.update (Function.update s.registers 150300 (s.registers 8)) 150301 (s.registers 13)}
def restored (s:MachineState):MachineState:={s with pc:=2,registers:=Function.update (Function.update s.registers 8 (s.registers 150300)) 13 (s.registers 150301)}
def protectShift (P:Program):=sequenceProgram saveShift (sequenceProgram P restoreShift)

theorem save_shift (s:MachineState):execute saveShift 2 {s with pc:=0}=some (saved s) ∧ Halted saveShift (saved s):=by
  constructor
  · simp [saved,saveShift,execute,step]
  · rfl

theorem restore_shift (s:MachineState):execute restoreShift 2 {s with pc:=0}=some (restored s) ∧ Halted restoreShift (restored s):=by
  constructor
  · simp [restored,restoreShift,execute,step]
  · rfl

/-- Preserve the actual two real components of the adaptive shift while
using the ordinary scratch registers to compute both bases. -/
theorem protect_shift (P:Program) (s f:MachineState) (t:ℕ)
    (ex:execute P t {saved s with pc:=0}=some f) (hf:Halted P f)
    (protectedRe:f.registers 150300=(saved s).registers 150300)
    (protectedIm:f.registers 150301=(saved s).registers 150301):
    ∃ g,execute (protectShift P) (2+1+(t+1+2)) {s with pc:=0}=some g ∧ Halted (protectShift P) g ∧
      g.memory=f.memory ∧ g.indices=f.indices ∧ g.registers 8=s.registers 8 ∧ g.registers 13=s.registers 13:=by
  obtain ⟨es,hs⟩:=save_shift s
  obtain ⟨er,hr⟩:=restore_shift f
  have finished:=execute_sequence P restoreShift {saved s with pc:=0} f (restored f) _ _ ex hf er
  have full:=execute_sequence saveShift (sequenceProgram P restoreShift) {s with pc:=0} (saved s) _ _ _ es hs finished
  refine ⟨_,full,halted_sequence _ _ _ (halted_sequence _ _ _ hr),rfl,rfl,?_,?_⟩
  · change (restored f).registers 8=s.registers 8
    simpa [restored,saved] using protectedRe
  · change (restored f).registers 13=s.registers 13
    simpa [restored,saved] using protectedIm

end NLARootAssemblyBasisWrite
end
