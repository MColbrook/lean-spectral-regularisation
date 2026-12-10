module

public import SpectralRegularisation.Implementation.StructuredNodeExtensionProgramWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredNodeExtensionTrace
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredNodeExtensionProgram NLAStructuredFreshNodesLoop

/-- Ordinary word copying and the actual fixed fresh-node tail are composed;
neither an encoded extended array nor successful subroutine traces are inputs. -/
theorem extension_trace (n N source destination : ℕ) (hSize : n ≤ N) (s : MachineState)
    (h : Inputs n N source destination s) (hSeparate : source+2*n ≤ destination) :
    ∃ ticks final, ChainExecution sources s ticks final ∧ ticks ≤ 12*n+9*(N-n)+26 ∧
      (∀ j<2*n, final.memory (destination+j)=s.memory (source+j)) ∧
      (∀ j<N-n, final.memory (destination+2*(n+j))=(17:ℝ)+(n+j:ℕ) ∧
        final.memory (destination+2*(n+j)+1)=0) ∧
      (∀ x, x<destination ∨ destination+2*N ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 18 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  let copyReady := run copyArguments {s with pc:=0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct copyArguments {s with pc:=0} rfl
  obtain ⟨hCount,hSource,hDest,hiArgs⟩ := copy_arguments n N source destination s h
  obtain ⟨tCopy,copied,heCopy,hhCopy,hWords,hmCopy,hCountCopy,hiCopy,htCopy⟩ :=
    copyWordsProgram_correct (2*n) source destination {copyReady with pc:=0} rfl hCount hSource hDest (Or.inr hSeparate)
  have hCopied : Inputs n N source destination copied :=
    Inputs.transfer n N source destination h (by intro i hi;exact (hiCopy i (by omega)).trans (hiArgs i hi))
  let tailReady := run tailArguments {copied with pc:=0}
  obtain ⟨heTailArgs,hhTailArgs,hpTailArgs⟩ := program_correct tailArguments {copied with pc:=0} rfl
  obtain ⟨hTailCount,hTailStart,hTailPointer,hiTailArgs⟩ := tail_arguments n N source destination copied hCopied
  obtain ⟨tTail,final,heTail,hhTail,hpTail,htTail,hwTail,hmTail,hPointer,hiTail,hrTail⟩ :=
    tailProgram_correct (N-n) n (destination+2*n) {tailReady with pc:=0} rfl hTailCount hTailStart hTailPointer
  have hTail := ChainExecution.cons NLAStructuredFreshNodes.tailProgram [] tailReady final final tTail 0 heTail hhTail (ChainExecution.nil final)
  have hTailArguments := ChainExecution.cons (program tailArguments) [NLAStructuredFreshNodes.tailProgram] copied tailReady final 6 _ heTailArgs hhTailArgs hTail
  have hCopy := ChainExecution.cons copyWordsProgram _ copyReady copied final tCopy _ heCopy hhCopy hTailArguments
  have hAll := ChainExecution.cons (program copyArguments) _ s copyReady final 5 _ heArgs hhArgs hCopy
  have hmArgs : copyReady.memory=s.memory := run_memory copyArguments _
  have hmTailArgs : tailReady.memory=copied.memory := run_memory tailArguments _
  have hrCopy := NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 9 tCopy
    {copyReady with pc:=0} copied copy_real_writes heCopy
  refine ⟨tCopy+tTail+15,final,?_,by omega,?_,?_,?_,?_,?_⟩
  · convert hAll using 1 <;> first | rfl | omega
  · intro j hj
    apply (hmTail (destination+j) (Or.inl (by omega))).trans
    change tailReady.memory (destination+j)=_
    rw [hmTailArgs,hWords j hj,hmArgs]
  · intro j hj
    have hAddress : destination+2*(n+j)=destination+2*n+2*j := by ring
    rw [hAddress]
    exact hwTail j hj
  · intro x hx
    have hOutTail : x<destination+2*n ∨ destination+2*n+2*(N-n) ≤ x := by omega
    have hOutCopy : x<destination ∨ destination+2*n ≤ x := by omega
    exact (hmTail x hOutTail).trans ((congrFun hmTailArgs x).trans ((hmCopy x hOutCopy).trans (congrFun hmArgs x)))
  · intro i hi
    exact (hiTail i hi).trans ((hiTailArgs i hi).trans ((hiCopy i (by omega)).trans (hiArgs i hi)))
  · intro i hi
    exact (hrTail i (by omega)).trans ((congrFun (run_reals tailArguments _) i).trans
      ((hrCopy i hi).trans (congrFun (run_reals copyArguments _) i)))

end NLAStructuredNodeExtensionTrace

