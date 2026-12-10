module

public import SpectralRegularisation.Implementation.RootBatchWidenMomentRowAddressWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentEmbed
open DeterministicSpectralRegularisation
def rowHeader (mode:RowKind):Program:=match mode with
  | .coeff=>[.literal 187504 1 1,.halt]
  | .top=>[.read 187504 187506 1,.halt]
  | .tail=>[.literal 187504 0 1,.halt]
def headerValue (mode:RowKind) (H:ℝ):ℝ:=match mode with | .coeff=>1 | .top=>H | .tail=>0
theorem row_header (mode:RowKind) (a:MachineState) (pc:a.pc=0):
    ∃ f,execute (rowHeader mode) 1 a=some f ∧ Halted (rowHeader mode) f ∧ f.indices=a.indices ∧ f.memory=a.memory ∧
     f.registers 187504=headerValue mode (a.memory (a.indices 187506)) ∧
     ∀ k,k≠187504 → f.registers k=a.registers k:=by
  let f:MachineState:={a with pc:=1,registers:=Function.update a.registers 187504 (headerValue mode (a.memory (a.indices 187506)))}
  refine ⟨f,?_,?_,rfl,rfl,by simp [f],fun k hk=>by simp [f,Function.update_of_ne hk]⟩
  · cases mode <;> simp [rowHeader,headerValue,execute,step,pc,f]
  · cases mode <;> rfl
end NLARootBatch.MomentEmbed
end
