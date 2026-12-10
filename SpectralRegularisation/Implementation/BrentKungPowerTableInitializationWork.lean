module

public import SpectralRegularisation.Implementation.BrentKungPowerTableCacheWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerTableInitialization
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
  NLABrentKungPowerTableProgram NLABrentKungPowerTableSetup NLABrentKungPowerTableCalls
  NLABrentKungPowerTableData NLABrentKungPowerTableCache NLABrentKungPowerTableAlgebra

/-- The zero array and coefficient one are actually written. No initialized
power table or execution witness is an input to this initialization trace. -/
theorem initialization_trace (radix e steps sbase mbase table B : ℕ) (he : 0<e)
    (hSourceSep : sbase+2*e≤table ∨ table+tableWords e steps≤sbase)
    (hModulusSep : mbase+2*(e+1)≤table ∨ table+tableWords e steps≤mbase)
    (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (s : MachineState) (hpc : s.pc=0) (hInput : Inputs e steps sbase mbase table B s)
    (hSource : ∀ i<e,readComplex s.memory sbase i=p.coeff i)
    (hModulus : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
    ∃ ticks ready,execute (powerTableProgram radix) ticks s=some ready ∧
      ready.pc=address radix 4 ∧
      Invariant radix e steps sbase mbase table B p M s 0 ready ∧
      ticks≤4*tableWords e steps+27 := by
  let initial := prepared radix 0 1 (initialAssignments radix) s
  have hInitialTrace : execute (powerTableProgram radix) ((initialAssignments radix).length+1) s=
      some initial := setup_execution radix 0 1 (initialAssignments radix) (by decide) rfl s
        (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
  have hInitialCache := initial_cache radix e steps sbase mbase table B s hInput
  obtain ⟨hOne,hCounter,hStride,hCurrent,hNext,hRows,hWords,hEnd,hCount,hBase⟩ :=
    initial_values radix {s with pc := 0}
  have hInitialMemory : initial.memory=s.memory := prepared_memory _ _ _ _ _
  obtain ⟨tz,zero,hZeroTrace,hZeroPc,hZeroWords,hZeroMemory,hZeroIndices,hZeroRegisters,hZeroClock⟩ :=
    zero_trace radix (tableWords e steps) table initial rfl
      (by
        change (run (initialAssignments radix) {s with pc := 0}).indices 0=tableWords e steps
        rw [hCount,hInput.degree,hInput.stepCount])
      (hBase.trans hInput.tableBase)
  have hZeroCache : Cache radix e steps sbase mbase table B 0 zero :=
    cache_of_high_frame _ _ _ _ _ _ _ _ initial zero hInitialCache
      (fun r hr => hZeroIndices r (by omega))
  let args := prepared radix 2 3 oneAssignments zero
  have hArgsTrace : execute (powerTableProgram radix) (oneAssignments.length+1) zero=some args :=
    setup_execution radix 2 3 oneAssignments (by decide) rfl zero hZeroPc
  have hArgsMemory : args.memory=zero.memory := prepared_memory _ _ _ _ _
  have hArgsCache : Cache radix e steps sbase mbase table B 0 args := by
    apply prepared_cache _ _ _ _ _ _ _ _ _ _ _ zero hZeroCache
    intro r hr
    simp [oneAssignments,destination]
    omega
  have hFirstSpan : 2*e≤tableWords e steps := by
    have h := row_span_in_table e steps table 0 (Nat.zero_le steps)
    rw [rowBase_zero] at h
    omega
  have hArgsZero : ∀ i<e,readComplex args.memory table i=0 := by
    intro i hi
    rw [hArgsMemory]
    apply Complex.ext <;>
      simp only [readComplex,Complex.zero_re,Complex.zero_im]
    · exact hZeroWords (2*i) (by omega)
    · exact hZeroWords (2*i+1) (by omega)
  have hArgsBase : args.indices 15=table :=
    (one_values {zero with pc := 0}).trans hZeroCache.tableBase
  obtain ⟨ready,hReadyTrace,hReadyPc,hReadyWords,hReadyMemory,hReadyIndices,hReadyRegisters⟩ :=
    one_trace radix e table args rfl he hArgsBase hArgsZero
  have hReadyCache : Cache radix e steps sbase mbase table B 0 ready :=
    cache_of_high_frame _ _ _ _ _ _ _ _ args ready hArgsCache (fun r _ => hReadyIndices r)
  have hFrame (x : ℕ) (hx : x<table ∨ table+tableWords e steps≤x) : ready.memory x=s.memory x := by
    have hxBase : x≠table := by omega
    rw [hReadyMemory x hxBase,hArgsMemory,hZeroMemory x hx,hInitialMemory]
  have hSourceReady (i : ℕ) (hi : i<e) : readComplex ready.memory sbase i=p.coeff i := by
    obtain ⟨hRe,hIm⟩ := source_word_outside_table e steps table sbase e i hSourceSep hi
    rw [NLAPolynomialPadCopy.readComplex_congr sbase i (hFrame _ hRe) (hFrame _ hIm)]
    exact hSource i hi
  have hModulusReady (i : ℕ) (hi : i<e+1) : readComplex ready.memory mbase i=M.coeff i := by
    obtain ⟨hRe,hIm⟩ := source_word_outside_table e steps table mbase (e+1) i hModulusSep hi
    rw [NLAPolynomialPadCopy.readComplex_congr mbase i (hFrame _ hRe) (hFrame _ hIm)]
    exact hModulus i hi
  have hTrace : execute (powerTableProgram radix)
      ((initialAssignments radix).length+1+tz+(oneAssignments.length+1)+3) s=some ready := by
    rw [execute_add,execute_add,execute_add,hInitialTrace,Option.bind_some,hZeroTrace,
      Option.bind_some,hArgsTrace,Option.bind_some,hReadyTrace]
  refine ⟨_,ready,hTrace,hReadyPc,?_,?_⟩
  · refine ⟨hReadyCache,?_,hSourceReady,hModulusReady,fun x hx _ => hFrame x hx,?_,?_⟩
    · intro r hr i hi
      have hR : r=0 := by omega
      subst r
      rw [rowBase_zero,powerResidue_zero e M p he hM hDegree]
      exact hReadyWords i hi
    · intro r hr
      exact (hReadyIndices r).trans
        ((prepared_index _ _ _ _ _ _ (by simp [oneAssignments,destination];omega)).trans
          ((hZeroIndices r (by omega)).trans
            (prepared_index _ _ _ _ _ _ (by simp [initialAssignments,destination];omega))))
    · intro r hr
      exact (hReadyRegisters r (by omega)).trans
        ((congrFun (prepared_registers radix 2 3 oneAssignments zero) r).trans
          ((hZeroRegisters r (by omega)).trans
            (congrFun (prepared_registers radix 0 1 (initialAssignments radix) s) r)))
  · simp only [initialAssignments,oneAssignments,List.length_cons,List.length_nil] at *
    omega

end NLABrentKungPowerTableInitialization
