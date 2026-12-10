module

public import SpectralRegularisation.Implementation.BrentKungCommonZeroDataWork

@[expose] public section

noncomputable section
namespace NLABrentKungCommonZeroInitialization
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLANaturalIndexCode
  NLABrentKungCommonZeroProgram NLABrentKungCommonZeroSetup NLABrentKungCommonZeroData

/-- Compute the genuine remainder f mod D and its GCD arena from ordinary
coefficients. Degree-zero D and a zero numerator are admitted. -/
theorem initial_prefix (power NF e fbase dbase B : ℕ) (hk : 2 ≤ 2^power)
    (f D : Polynomial ℂ) (hf : f.degree < (NF : WithBot ℕ))
    (hD : D.Monic) (hDegree : D.natDegree=e)
    (hFBefore : fbase+2*NF ≤ B) (hDBefore : dbase+2*(e+1) ≤ B)
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs NF e fbase dbase B initial)
    (hFWords : ∀ i < NF,readComplex initial.memory fbase i=f.coeff i)
    (hDWords : ∀ i < e+1,readComplex initial.memory dbase i=D.coeff i) :
    ∃ ticks final,execute (commonZeroProgram power) ticks initial=some final ∧
      final.pc=address power 2 ∧ Cache power NF e fbase dbase B final ∧
      (∀ i < e,readComplex final.memory B i=(f%D).coeff i) ∧
      (∀ i < e+1,readComplex final.memory dbase i=D.coeff i) ∧
      (∀ x,x < B ∨ gcdArena power NF e B ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,28200 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      ticks ≤ (reductionAssignments power).length+1+
        (NLAPolynomialRemainderNodeCalls.divisionClock (2^power) NF (e+1) e+19*e+50) := by
  let args:=prepared power 0 1 (reductionAssignments power) initial
  have hPc : initial.pc=address power 0 := hpc
  have hArgsRun:=setup_execution power 0 1 (reductionAssignments power) (by decide) rfl initial hPc
  have hArgsMem : args.memory=initial.memory:=prepared_memory _ _ _ _ _
  have hArgsCache:=reduction_cache power NF e fbase dbase B initial hInput
  obtain ⟨hN,hCount,hF,hDBase,hArena,hCapacity,hOutput,hCount',hGcd⟩:=
    reduction_values power NF e fbase dbase B {initial with pc:=0}
      ⟨hInput.numerator_count,hInput.numerator,hInput.degree,hInput.divisor,hInput.arena⟩
  obtain ⟨ticks,result,hRun,hResultPc,hWords,hMemory,hIndices,hReals,hClock⟩:=
    NLABrentKungCommonZeroReduction.reduction_trace power NF e fbase dbase B hk f D hf hD hDegree hFBefore hDBefore
      args rfl hN hCount hF hDBase hArena hCapacity hOutput
      (by simpa only [hArgsMem] using hFWords) (by simpa only [hArgsMem] using hDWords)
  have hCache : Cache power NF e fbase dbase B result :=
    cache_of_frame _ _ _ _ _ _ args result hArgsCache (fun i hi hu=>hIndices i (by omega))
  refine ⟨(reductionAssignments power).length+1+ticks,result,?_,hResultPc,hCache,hWords,?_,?_,?_,?_,by omega⟩
  · rw [execute_add,hArgsRun,Option.bind_some,hRun]
  · intro i hi
    rw [NLAPolynomialPadCopy.readComplex_congr dbase i
      (hMemory _ (Or.inl (by omega))) (hMemory _ (Or.inl (by omega)))]
    simpa only [hArgsMem] using hDWords i hi
  · intro x hx
    rw [hMemory x hx,hArgsMem]
  · intro i hi
    exact (hIndices i (by omega)).trans (prepared_index _ _ _ i _ initial
      (by simp [reductionAssignments,destination];omega))
  · intro i hi
    exact (hReals i (by omega)).trans (congrFun (prepared_registers _ _ _ _ _) i)

end NLABrentKungCommonZeroInitialization
end
