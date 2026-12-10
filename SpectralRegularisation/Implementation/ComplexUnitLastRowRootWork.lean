module

public import SpectralRegularisation.Implementation.ComplexUnitLastRowDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAComplexUnitLastRowRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAComplexUnitLastRowProgram NLAComplexUnitLastRowCalls NLAComplexUnitLastRowData

structure Output (k output ticks : ℕ) (initial final : MachineState) : Prop where
 execution : execute (unitRowProgram 0) ticks initial=some final
 halted : Halted (unitRowProgram 0) final
 count : final.indices 0=k+1
 output_eq : final.indices 15=output
 end_eq : final.indices 16=output+2*(k+1)
 frontier : final.indices 17=output+2*(k+1)
 zeros : ∀i,i< k → readComplex final.memory output i=0
 last : readComplex final.memory output k=1
 memory : ∀x,x< output ∨ output+2*(k+1)≤ x → final.memory x=initial.memory x
 indices : ∀i,49600≤ i → final.indices i=initial.indices i
 reals : ∀i,32≤ i → final.registers i=initial.registers i
 clock : ticks≤8*(k+1)+40

theorem unitRowProgram_correct (k output : ℕ) (s : MachineState)
    (hp : s.pc=0) (hk : s.indices 49400=k) (ho : s.indices 49401=output) :
    ∃ticks final,Output k output ticks s final := by
  let args:=prepared 0 0 1 setupAssignments s
  have hSetup : execute (unitRowProgram 0) 13 s=some args :=
    setup_execution 0 0 1 setupAssignments (by decide) rfl s hp
  have hCache:=setup_cached 0 k output s hk ho
  obtain ⟨h0,h16⟩:=setup_arguments 0 k output s hk ho
  let start : MachineState:={args with pc:=0}
  obtain ⟨tz,zeroed,heZ,hhZ,hpcZ,hWords,hMemory,h0Z,hIZ,hRZ,hCZ⟩:=
    NLAZeroWordArray.zeroProgram_correct (2*(k+1)) output start rfl h0 h16
  let first:=callResult 0 1 2 zeroed
  have hFirst : execute (unitRowProgram 0) (tz+1) args=some first :=
    execute_call 0 1 2 NLAZeroWordArray.zeroProgram (by decide) rfl args zeroed
      (prepared_pc 0 0 1 setupAssignments s) tz heZ hhZ
  have hzCache : Cached k output zeroed :=
    cached_high_transfer k output 4 args zeroed hCache (by decide) hIZ
  have hfCache:=cached_callResult 0 1 2 k output zeroed hzCache
  let writeArgs:=prepared 0 2 3 copyAssignments first
  have hPrepare : execute (unitRowProgram 0) 2 first=some writeArgs :=
    setup_execution 0 2 3 copyAssignments (by decide) rfl first
      (callResult_pc 0 1 2 zeroed)
  have hwCache:=cached_prepared 0 2 3 k output first hfCache copyAssignments (Or.inl rfl)
  have hOneAt:=copy_arguments 0 k output first hfCache
  let oneStart : MachineState:={writeArgs with pc:=0}
  obtain ⟨written,heOne,hhOne,hValue,hOneMem,hOneIndices,hOneReals⟩:=
    NLAComplexOneWord.oneProgram_correct oneStart rfl
  let second:=callResult 0 3 4 written
  have hSecond : execute (unitRowProgram 0) 3 writeArgs=some second :=
    execute_call 0 3 4 NLAComplexOneWord.oneProgram (by decide) rfl writeArgs written
      (prepared_pc 0 2 3 copyAssignments first) 2 heOne hhOne
  have hwc : Cached k output written :=
    cached_high_transfer k output 49540 writeArgs written hwCache (by decide)
      (fun i _=>congrFun hOneIndices i)
  have hsCache:=cached_callResult 0 3 4 k output written hwc
  let final:=prepared 0 4 5 returnAssignments second
  have hReturn : execute (unitRowProgram 0) 5 second=some final :=
    setup_execution 0 4 5 returnAssignments (by decide) rfl second
      (callResult_pc 0 3 4 written)
  have hmArgs : start.memory=s.memory := prepared_memory 0 0 1 setupAssignments s
  have hmOne : oneStart.memory=zeroed.memory :=
    (prepared_memory 0 2 3 copyAssignments first).trans (callResult_memory 0 1 2 zeroed)
  have hmFinal : final.memory=written.memory :=
    (prepared_memory 0 4 5 returnAssignments second).trans (callResult_memory 0 3 4 written)
  have hOneValue : written.memory (output+2*k)=1 := by
    rw [←hOneAt]
    exact hValue
  have hKeep (x : ℕ) (hx : x≠output+2*k) : written.memory x=zeroed.memory x :=
    (hOneMem x (by change x≠writeArgs.indices 16;rw [hOneAt];exact hx)).trans
      (congrFun hmOne x)
  have hA : execute (unitRowProgram 0) (13+(tz+1)) s=some first := by
    rw [execute_add,hSetup,Option.bind_some,hFirst]
  have hB : execute (unitRowProgram 0) (2+3) first=some second := by
    rw [execute_add,hPrepare,Option.bind_some,hSecond]
  obtain ⟨r0,r15,r16,r17⟩:=return_arguments 0 k output second hsCache
  refine ⟨(13+(tz+1))+((2+3)+5),final,?_,returned_halted 0 second,
    r0,r15,r16,r17,?_,?_,?_,?_,?_,by omega⟩
  · rw [execute_add,hA,Option.bind_some,execute_add,hB,Option.bind_some,hReturn]
  · intro i hi
    rw [hmFinal]
    apply Complex.ext
    · change written.memory (output+2*i)=0
      exact (hKeep _ (by omega)).trans (hWords (2*i) (by omega))
    · change written.memory (output+2*i+1)=0
      exact (hKeep _ (by omega)).trans
        (by simpa only [Nat.add_assoc] using hWords (2*i+1) (by omega))
  · rw [hmFinal]
    apply Complex.ext
    · exact hOneValue
    · change written.memory (output+2*k+1)=0
      exact (hKeep _ (by omega)).trans
        (by simpa only [Nat.add_assoc] using hWords (2*k+1) (by omega))
  · intro x hx
    rw [hmFinal]
    exact (hKeep x (by omega)).trans ((hMemory x hx).trans (congrFun hmArgs x))
  · intro i hi
    exact (setting_high 0 4 5 returnAssignments second (Or.inr (Or.inr rfl)) i hi).trans
      ((congrFun (callResult_indices 0 3 4 written) i).trans
        ((congrFun hOneIndices i).trans
          ((setting_high 0 2 3 copyAssignments first (Or.inr (Or.inl rfl)) i hi).trans
            ((congrFun (callResult_indices 0 1 2 zeroed) i).trans
              ((hIZ i (by omega)).trans
                (setting_high 0 0 1 setupAssignments s (Or.inl rfl) i hi))))))
  · intro i hi
    exact (congrFun (prepared_reals 0 4 5 returnAssignments second) i).trans
      ((congrFun (callResult_reals 0 3 4 written) i).trans
        ((hOneReals i (by omega)).trans
          ((congrFun (prepared_reals 0 2 3 copyAssignments first) i).trans
            ((congrFun (callResult_reals 0 1 2 zeroed) i).trans
              ((hRZ i (by omega)).trans
                (congrFun (prepared_reals 0 0 1 setupAssignments s) i))))))

end NLAComplexUnitLastRowRoot
