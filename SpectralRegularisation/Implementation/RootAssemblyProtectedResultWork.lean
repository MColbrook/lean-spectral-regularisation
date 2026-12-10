module


public import SpectralRegularisation.Implementation.RootAssemblyLiteralStoredMatrixWork
public import SpectralRegularisation.Implementation.RootAssemblyFirstPublicPrefixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPublicError
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement

def protect (code:Program):Program:=sequenceProgram NLALiteralInputCopy.copyInputProgram (NLALiteralMemoryShift.instructions 0 code)

/-- Run the given code in the already verified shifted-memory simulator. Its
first literal copy preserves the input words for the public perturbation decoder. -/
theorem protect_run (code:Program) (n:ℕ) (A:CMatrix n) (δ:ℝ) (t:ℕ) (f:MachineState)
    (ex:execute code t (initialState n A δ)=some f) (hf:Halted code f) :
    let k:=NLALiteralInputCopy.length n
    ∃ c g,execute (protect code) (c+1+2*t) (initialState n A δ)=some g ∧ Halted (protect code) g ∧
      c≤6*k+17 ∧ g.indices 0=k ∧ g.indices 30=n ∧
      (∀ j,g.indices (NLALiteralMemoryShift.bank j)=f.indices j) ∧ (∀ j,g.memory (k+j)=f.memory j) ∧
      (∀ j,j<k → g.memory j=(initialState n A δ).memory j) := by
  intro k
  let init:=initialState n A δ
  obtain ⟨tc,copied,ec,hc,ct,base,saved,idx,regs,mem,low⟩:=NLALiteralInputCopy.copied_input_with_clock n A δ
  have start:NLALiteralMemoryShift.Sim k init.memory init {copied with pc:=0}:=⟨rfl,base,regs,idx,mem,low⟩
  obtain ⟨done,he,sim⟩:=NLALiteralMemoryShift.simulate_execute code t init {copied with pc:=0} f start ex
  have halt:=NLALiteralMemoryShift.simulate_halted code f done sim hf
  have dim:done.indices 30=n:=(execute_keeps_index _ 30 _ _ _ (NLALiteralMemoryShift.saved_dimension code 0) he).trans saved
  have both:=execute_sequence NLALiteralInputCopy.copyInputProgram (NLALiteralMemoryShift.instructions 0 code)
    init copied done tc (2*t) ec hc he
  exact ⟨tc,_,both,halted_sequence _ _ _ halt,ct,sim.base,dim,sim.idx,sim.memory,sim.memoryBelow⟩

end NLARootAssemblyPublicError
end
