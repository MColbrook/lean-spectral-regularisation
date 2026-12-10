module

public import SpectralRegularisation.Implementation.OrdinaryComplexConcatenateDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAOrdinaryComplexConcatenateRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAOrdinaryComplexConcatenateProgram NLAOrdinaryComplexConcatenateCalls
open NLAOrdinaryComplexConcatenateData

structure Output (a b left right output ticks : ℕ) (initial final : MachineState) : Prop where
 execution : execute (concatProgram 0) ticks initial=some final
 halted : Halted (concatProgram 0) final
 count_eq : final.indices 0=a+b
 output_eq : final.indices 15=output
 end_eq : final.indices 16=output+2*(a+b)
 frontier : final.indices 17=output+2*(a+b)
 left_words : ∀i,i< a → readComplex final.memory output i=readComplex initial.memory left i
 right_words : ∀i,i< b → readComplex final.memory output (a+i)=readComplex initial.memory right i
 memory : ∀x,x< output ∨ output+2*(a+b)≤ x → final.memory x=initial.memory x
 indices : ∀i,49900≤ i → final.indices i=initial.indices i
 reals : ∀i,32≤ i → final.registers i=initial.registers i
 clock : ticks≤12*(a+b)+50

theorem shifted_read (memory : ℕ→ℝ) (base offset i : ℕ) :
    readComplex memory (base+2*offset) i=readComplex memory base (offset+i) := by
  apply Complex.ext
  · change memory ((base+2*offset)+2*i)=memory (base+2*(offset+i))
    congr 1
    ring
  · change memory ((base+2*offset)+2*i+1)=memory (base+2*(offset+i)+1)
    congr 1
    ring

theorem concatProgram_correct (a b left right output : ℕ) (s : MachineState)
    (hp : s.pc=0) (ha : s.indices 49650=a) (hb : s.indices 49651=b)
    (hl : s.indices 49652=left) (hr : s.indices 49653=right)
    (ho : s.indices 49654=output)
    (hLeft : left+2*a≤ output) (hRight : right+2*b≤ output) :
    ∃ticks final,Output a b left right output ticks s final := by
  let args:=prepared 0 0 1 setupAssignments s
  have hSetup : execute (concatProgram 0) 16 s=some args :=
    setup_execution 0 0 1 setupAssignments (by decide) rfl s hp
  have hCache:=setup_cached 0 a b left right output s ha hb hl hr ho
  obtain ⟨h0,h15,h16⟩:=setup_arguments 0 a b left right output s ha hb hl hr ho
  let start : MachineState:={args with pc:=0}
  obtain ⟨ta,first,heA,hhA,hWA,hMA,h0A,hIA,hCA⟩:=
    copyWordsProgram_correct (2*a) left output start rfl h0 h15 h16 (Or.inr hLeft)
  have hRA:=NLAOrdinaryRowAppendData.copy_real_frame ta start first heA
  let firstDone:=callResult 0 1 2 first
  have hFirst : execute (concatProgram 0) (ta+1) args=some firstDone :=
    execute_call 0 1 2 copyWordsProgram (by decide) rfl args first
      (prepared_pc 0 0 1 setupAssignments s) ta heA hhA
  have hcFirst : Cached a b left right output first :=
    cached_high_transfer a b left right output 7 args first hCache (by decide) hIA
  have hdCache:=cached_callResult 0 1 2 a b left right output first hcFirst
  let copyArgs:=prepared 0 2 3 copyAssignments firstDone
  have hPrepare : execute (concatProgram 0) 4 firstDone=some copyArgs :=
    setup_execution 0 2 3 copyAssignments (by decide) rfl firstDone
      (callResult_pc 0 1 2 first)
  have hcArgs:=cached_prepared 0 2 3 a b left right output firstDone hdCache
    copyAssignments (Or.inl rfl)
  obtain ⟨c0,c15,c16⟩:=copy_arguments 0 a b left right output firstDone hdCache
  let copyStart : MachineState:={copyArgs with pc:=0}
  obtain ⟨tb,copied,heB,hhB,hWB,hMB,h0B,hIB,hCB⟩:=
    copyWordsProgram_correct (2*b) right (output+2*a) copyStart rfl c0 c15 c16
      (Or.inr (by omega))
  have hRB:=NLAOrdinaryRowAppendData.copy_real_frame tb copyStart copied heB
  let secondDone:=callResult 0 3 4 copied
  have hSecond : execute (concatProgram 0) (tb+1) copyArgs=some secondDone :=
    execute_call 0 3 4 copyWordsProgram (by decide) rfl copyArgs copied
      (prepared_pc 0 2 3 copyAssignments firstDone) tb heB hhB
  have hcCopied : Cached a b left right output copied :=
    cached_high_transfer a b left right output 7 copyArgs copied hcArgs (by decide) hIB
  have hsCache:=cached_callResult 0 3 4 a b left right output copied hcCopied
  let final:=prepared 0 4 5 returnAssignments secondDone
  have hReturn : execute (concatProgram 0) 5 secondDone=some final :=
    setup_execution 0 4 5 returnAssignments (by decide) rfl secondDone
      (callResult_pc 0 3 4 copied)
  have hmArgs : start.memory=s.memory := prepared_memory 0 0 1 setupAssignments s
  have hmCopyArgs : copyStart.memory=first.memory :=
    (prepared_memory 0 2 3 copyAssignments firstDone).trans (callResult_memory 0 1 2 first)
  have hmFinal : final.memory=copied.memory :=
    (prepared_memory 0 4 5 returnAssignments secondDone).trans (callResult_memory 0 3 4 copied)
  have hA : execute (concatProgram 0) (16+(ta+1)) s=some firstDone := by
    rw [execute_add,hSetup,Option.bind_some,hFirst]
  have hB : execute (concatProgram 0) (4+(tb+1)) firstDone=some secondDone := by
    rw [execute_add,hPrepare,Option.bind_some,hSecond]
  obtain ⟨r0,r15,r16,r17⟩:=return_arguments 0 a b left right output secondDone hsCache
  refine ⟨(16+(ta+1))+((4+(tb+1))+5),final,?_,returned_halted 0 secondDone,
    r0,r15,r16,r17,?_,?_,?_,?_,?_,by omega⟩
  · rw [execute_add,hA,Option.bind_some,execute_add,hB,Option.bind_some,hReturn]
  · intro i hi
    rw [hmFinal]
    have hKeep : readComplex copied.memory output i=readComplex first.memory output i := by
      apply Complex.ext
      · exact (hMB (output+2*i) (Or.inl (by omega))).trans (congrFun hmCopyArgs _)
      · exact (hMB (output+2*i+1) (Or.inl (by omega))).trans (congrFun hmCopyArgs _)
    rw [hKeep]
    have h:=copied_complex_words start.memory first.memory left output a i hWA hi
    exact h.trans (by rw [hmArgs])
  · intro i hi
    rw [hmFinal,←shifted_read copied.memory output a i]
    have h:=copied_complex_words copyStart.memory copied.memory right (output+2*a) b i hWB hi
    refine h.trans ?_
    rw [hmCopyArgs]
    apply Complex.ext
    · exact (hMA (right+2*i) (Or.inl (by omega))).trans (congrFun hmArgs _)
    · exact (hMA (right+2*i+1) (Or.inl (by omega))).trans (congrFun hmArgs _)
  · intro x hx
    rw [hmFinal]
    have hxB : x< output+2*a ∨ output+2*a+2*b≤ x := by omega
    have hxA : x< output ∨ output+2*a≤ x := by omega
    exact (hMB x hxB).trans ((congrFun hmCopyArgs x).trans
      ((hMA x hxA).trans (congrFun hmArgs x)))
  · intro i hi
    exact (setting_high 0 4 5 returnAssignments secondDone (Or.inr (Or.inr rfl)) i hi).trans
      ((congrFun (callResult_indices 0 3 4 copied) i).trans
        ((hIB i (by omega)).trans
          ((setting_high 0 2 3 copyAssignments firstDone (Or.inr (Or.inl rfl)) i hi).trans
            ((congrFun (callResult_indices 0 1 2 first) i).trans
              ((hIA i (by omega)).trans
                (setting_high 0 0 1 setupAssignments s (Or.inl rfl) i hi))))))
  · intro i hi
    exact (congrFun (prepared_reals 0 4 5 returnAssignments secondDone) i).trans
      ((congrFun (callResult_reals 0 3 4 copied) i).trans
        ((hRB i hi).trans
          ((congrFun (prepared_reals 0 2 3 copyAssignments firstDone) i).trans
            ((congrFun (callResult_reals 0 1 2 first) i).trans
              ((hRA i hi).trans
                (congrFun (prepared_reals 0 0 1 setupAssignments s) i))))))

end NLAOrdinaryComplexConcatenateRoot
