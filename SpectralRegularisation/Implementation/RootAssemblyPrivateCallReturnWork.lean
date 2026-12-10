module


public import SpectralRegularisation.Implementation.RootAssemblyPrivateReturnCopyWork
public import SpectralRegularisation.Implementation.RootAssemblyPrivateReturnDecodeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPrivateReturn
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootAssemblyPrivateArena
  NLARootAssemblyPrivateTransfer NLARootAssemblyPrivateEntry NLARootAssemblyPrivateDescent

def callAndReturn (l k : Fin 4) (child : Program) :=
  sequenceProgram (instructions k 0 child) (returnProgram l k)

theorem call_return (l k : Fin 4) (ne : l≠k) (a d : ℕ) {orig : ℕ→ℝ} (input result phys : MachineState)
    (child : Program) (ticks : ℕ) (sim : Sim k (a+k.val) orig input {phys with pc:=0})
    (dim : phys.indices (bank l 150083)=d) (ex : execute child ticks input=some result) (halt : Halted child result) :
    let frontier:=phys.indices (bank l 31)
    ∃ f,execute (callAndReturn l k child) (3*ticks+1+(6*words d+21)) {phys with pc:=0}=some f ∧
      Halted (callAndReturn l k child) f ∧ f.indices 0=a+l.val ∧ f.indices 2=4 ∧
      f.indices (bank l 150100)=frontier ∧ f.indices (bank l 31)=frontier+words d ∧
      decodeOutput d (fun i=>f.memory (a+l.val+4*(f.indices (bank l 150100)+i)))=decodeOutput d result.memory ∧
      (∀ i,i<frontier → f.memory (a+l.val+4*i)=phys.memory (a+l.val+4*i)) ∧
      (∀ i,i≠31 → i≠150100 → f.indices (bank l i)=phys.indices (bank l i)) ∧
      (∀ i,f.registers (bank l i)=phys.registers (bank l i)) := by
  intro frontier
  obtain ⟨mid,ea,ha,sa,fr⟩:=run_private k a child input {phys with pc:=0} result ticks sim ex halt
  have keep:=fr l ne
  obtain ⟨o,eo,ho,rr⟩:=return_copy l k ne mid a d frontier sa.offset sa.stride (keep.indices 31)
    ((keep.indices _).trans dim)
  have combined:=execute_sequence (instructions k 0 child) (returnProgram l k) {phys with pc:=0} mid o _ _ ea ha eo
  let f:=relocateState (instructions k 0 child).length o
  refine ⟨f,combined,halted_sequence _ _ _ ho,rr.offset,rr.stride,rr.outputPointer,rr.frontierWord,?_,?_,?_,?_⟩
  · apply decoded_words
    intro i hi
    change o.memory (a+l.val+4*(o.indices (bank l 150100)+i))=_
    rw [rr.outputPointer]
    exact (rr.output i hi).trans (sa.memory i)
  · intro i hi
    exact (rr.frame _ (fun j _=>by omega)).trans (keep.memory i)
  · intro i n1 n2
    exact (rr.indices _ (by unfold bank;omega) (by simpa using n1) (by simpa using n2)).trans (keep.indices i)
  · intro i
    exact (rr.reals _ (by unfold bank;omega)).trans (keep.reals i)

end NLARootAssemblyPrivateReturn
end
