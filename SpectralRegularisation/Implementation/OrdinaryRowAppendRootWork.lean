module

public import SpectralRegularisation.Implementation.OrdinaryRowAppendDataWork
public import SpectralRegularisation.Implementation.OrdinaryPaddedCoefficientRowWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAOrdinaryRowAppendRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAOrdinaryRowAppendProgram NLAOrdinaryRowAppendCalls NLAOrdinaryRowAppendData

structure Output (count source tail output ticks : ℕ) (initial final : MachineState) : Prop where
 execution : execute (appendProgram 0) ticks initial=some final
 halted : Halted (appendProgram 0) final
 count_eq : final.indices 0=count+1
 sourceCount : final.indices 1=count
 output_eq : final.indices 15=output
 end_eq : final.indices 16=output+2*(count+1)
 frontier : final.indices 17=output+2*(count+1)
 entries : ∀i,i< count → readComplex final.memory output i=readComplex initial.memory source i
 last : readComplex final.memory output count=readComplex initial.memory tail 0
 memory : ∀x,x< output ∨ output+2*(count+1)≤ x → final.memory x=initial.memory x
 indices : ∀i,49600≤ i → final.indices i=initial.indices i
 reals : ∀i,32≤ i → final.registers i=initial.registers i
 clock : ticks≤19*(count+1)+80

theorem appendProgram_correct (count source tail output : ℕ) (s : MachineState)
    (hp : s.pc=0) (hc : s.indices 49500=count) (hs : s.indices 49501=source)
    (ht : s.indices 49502=tail) (ho : s.indices 49503=output)
    (hSource : source+2*count≤ output) (hTail : tail+2≤ output) :
    ∃ticks final,Output count source tail output ticks s final := by
  let args:=prepared 0 0 1 setupAssignments s
  have hSetup : execute (appendProgram 0) 17 s=some args :=
    setup_execution 0 0 1 setupAssignments (by decide) rfl s hp
  have hCache:=setup_cached 0 count source tail output s hc hs ht ho
  obtain ⟨h0,h1,h16,h17⟩:=setup_arguments 0 count source tail output s hc hs ht ho
  let start : MachineState:={args with pc:=0}
  obtain ⟨tp,padded,heP,hhP,hPrefix,hPadMem,hPadIndices,hPadReals,hPadClock⟩:=
    NLAOrdinaryPaddedCoefficientRow.rowProgram_correct (count+1) count source output
      (by omega) (Or.inr (Or.inr hSource)) start rfl h0 h1 h16 h17
  let first:=callResult 0 1 2 padded
  have hFirst : execute (appendProgram 0) (tp+1) args=some first :=
    execute_call 0 1 2 NLAPolynomialPadCopy.padCopyProgram (by decide) rfl
      args padded (prepared_pc 0 0 1 setupAssignments s) tp heP hhP
  have hpCache : Cached count source tail output padded :=
    cached_high_transfer 0 count source tail output 34 args padded hCache (by decide) hPadIndices
  have hfCache:=cached_callResult 0 1 2 count source tail output padded hpCache
  let copyArgs:=prepared 0 2 3 copyAssignments first
  have hArgs : execute (appendProgram 0) 4 first=some copyArgs :=
    setup_execution 0 2 3 copyAssignments (by decide) rfl first (callResult_pc 0 1 2 padded)
  have hcArgs:=cached_prepared 0 2 3 count source tail output first hfCache
    copyAssignments (Or.inl rfl)
  obtain ⟨c0,c15,c16⟩:=copy_arguments 0 count source tail output first hfCache
  let copyStart : MachineState:={copyArgs with pc:=0}
  obtain ⟨tc,copied,heC,hhC,hWords,hCopyMem,hCopy0,hCopyIndices,hCopyClock⟩:=
    copyWordsProgram_correct 2 tail (output+2*count) copyStart rfl c0 c15 c16
      (Or.inr (by omega))
  have hCopyReals:=copy_real_frame tc copyStart copied heC
  let second:=callResult 0 3 4 copied
  have hSecond : execute (appendProgram 0) (tc+1) copyArgs=some second :=
    execute_call 0 3 4 copyWordsProgram (by decide) rfl copyArgs copied
      (prepared_pc 0 2 3 copyAssignments first) tc heC hhC
  have hcCopied : Cached count source tail output copied :=
    cached_high_transfer 0 count source tail output 7 copyArgs copied hcArgs (by decide) hCopyIndices
  have hsCache:=cached_callResult 0 3 4 count source tail output copied hcCopied
  let final:=prepared 0 4 5 returnAssignments second
  have hReturn : execute (appendProgram 0) 6 second=some final :=
    setup_execution 0 4 5 returnAssignments (by decide) rfl second (callResult_pc 0 3 4 copied)
  have hA : execute (appendProgram 0) (17+(tp+1)) s=some first := by
    rw [execute_add,hSetup,Option.bind_some,hFirst]
  have hB : execute (appendProgram 0) (4+(tc+1)) first=some second := by
    rw [execute_add,hArgs,Option.bind_some,hSecond]
  have hmArgs : args.memory=s.memory := prepared_memory 0 0 1 setupAssignments s
  have hmCopyArgs : copyArgs.memory=padded.memory :=
    (prepared_memory 0 2 3 copyAssignments first).trans (callResult_memory 0 1 2 padded)
  have hmFinal : final.memory=copied.memory :=
    (prepared_memory 0 4 5 returnAssignments second).trans (callResult_memory 0 3 4 copied)
  have hpMemory (x : ℕ) (hx : x< output ∨ output+2*(count+1)≤ x) :
      padded.memory x=s.memory x :=
    (hPadMem x hx).trans (congrFun hmArgs x)
  have hcMemory (x : ℕ) (hx : x< output+2*count ∨ output+2*count+2≤ x) :
      copied.memory x=padded.memory x :=
    (hCopyMem x hx).trans (congrFun hmCopyArgs x)
  obtain ⟨r0,r1,r15,r16,r17⟩:=return_arguments 0 count source tail output second hsCache
  refine ⟨(17+(tp+1))+((4+(tc+1))+6),final,?_,returned_halted 0 second,
    r0,r1,r15,r16,r17,?_,?_,?_,?_,?_,?_⟩
  · rw [execute_add,hA,Option.bind_some,execute_add,hB,Option.bind_some,hReturn]
  · intro i hi
    rw [hmFinal]
    have hf : readComplex copied.memory output i=readComplex padded.memory output i := by
      apply Complex.ext
      · exact hcMemory (output+2*i) (Or.inl (by omega))
      · exact hcMemory (output+2*i+1) (Or.inl (by omega))
    rw [hf]
    have h:=hPrefix i (by omega)
    rw [if_pos hi] at h
    exact h.trans (by rw [show start.memory=s.memory from hmArgs])
  · rw [hmFinal]
    apply Complex.ext
    · change copied.memory (output+2*count)=s.memory tail
      calc
        _=copyArgs.memory tail := by simpa only [Nat.add_zero] using hWords 0 (by decide)
        _=padded.memory tail := congrFun hmCopyArgs tail
        _=s.memory tail := hpMemory tail (Or.inl (by omega))
    · change copied.memory (output+2*count+1)=s.memory (tail+1)
      calc
        _=copyArgs.memory (tail+1) := hWords 1 (by decide)
        _=padded.memory (tail+1) := congrFun hmCopyArgs (tail+1)
        _=s.memory (tail+1) := hpMemory (tail+1) (Or.inl (by omega))
  · intro x hx
    rw [hmFinal]
    exact (hcMemory x (by omega)).trans (hpMemory x hx)
  · intro i hi
    exact (setting_high 0 4 5 returnAssignments second (Or.inr (Or.inr rfl)) i hi).trans
      ((congrFun (callResult_indices 0 3 4 copied) i).trans
        ((hCopyIndices i (by omega)).trans
          ((setting_high 0 2 3 copyAssignments first (Or.inr (Or.inl rfl)) i hi).trans
            ((congrFun (callResult_indices 0 1 2 padded) i).trans
              ((hPadIndices i (by omega)).trans
                (setting_high 0 0 1 setupAssignments s (Or.inl rfl) i hi))))))
  · intro i hi
    exact (congrFun (prepared_reals 0 4 5 returnAssignments second) i).trans
      ((congrFun (callResult_reals 0 3 4 copied) i).trans
        ((hCopyReals i hi).trans
          ((congrFun (prepared_reals 0 2 3 copyAssignments first) i).trans
            ((congrFun (callResult_reals 0 1 2 padded) i).trans
              ((hPadReals i (by omega)).trans
                (congrFun (prepared_reals 0 0 1 setupAssignments s) i))))))
  · omega

end NLAOrdinaryRowAppendRoot
