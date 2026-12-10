module

public import SpectralRegularisation.Implementation.BrentKungInverseRepresentativeReductionCallWork

@[expose] public section

noncomputable section
namespace NLABrentKungInverseRepresentativeInitialization
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLANaturalIndexCode
  NLABrentKungInverseRepresentativeProgram NLABrentKungInverseRepresentativeSetup
  NLABrentKungInverseRepresentativeTransport NLABrentKungInverseRepresentativeReductionCall

/-- Both the reduction geometry and the denominator remainder are actually
computed from the ordinary starting metadata and words. -/
theorem initial_prefix (backend : NLAExternalUniformMatrixBackend.UniformBackend)
    (power NP NV e a b m B : ℕ) (hk : 2 ≤ 2^power)
    (v M : Polynomial ℂ) (hv : v.degree < (NV : WithBot ℕ))
    (hM : M.Monic) (hDegree : M.natDegree=e)
    (hb : b+2*NV ≤ B) (hm : m+2*(e+1) ≤ B)
    (s : MachineState) (hpc : s.pc=0) (hInputs : Inputs NP NV e a b m B s)
    (hVWords : ∀ i < NV,readComplex s.memory b i=v.coeff i)
    (hMWords : ∀ i < e+1,readComplex s.memory m i=M.coeff i) :
    ∃ ticks final,execute (inverseRepresentativeProgram backend power) ticks s=some final ∧
      final.pc=address backend power 2 ∧ Cache power NP NV e a b m B final ∧
      (∀ i < e,readComplex final.memory B i=(v%M).coeff i) ∧
      (∀ x,x < B ∨ gcdArena power NV e B ≤ x → final.memory x=s.memory x) ∧
      (∀ i,26200 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → final.registers i=s.registers i) ∧
      ticks ≤ (reductionAssignments power).length+1+
        NLAPolynomialRemainderNodeCalls.divisionClock (2^power) NV (e+1) e+19*e+50 := by
  let args:=prepared backend power 0 1 (reductionAssignments power) s
  have hArgsExec:=setup_execution backend power 0 1 (reductionAssignments power) (by decide) rfl s
    (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
  have hArgsMem : args.memory=s.memory:=prepared_memory _ _ _ _ _ _
  obtain ⟨hCache,hNV,hCount,hVB,hMB,hA,hC,hO⟩:=
    reduction_values power NP NV e a b m B {s with pc:=0}
      (inputs_of_frame _ _ _ _ _ _ _ s _ hInputs (by intro i hi;rfl))
  have hArgsCache : Cache power NP NV e a b m B args :=
    cache_of_frame _ _ _ _ _ _ _ _ _ _ hCache (by intro i hi;rfl)
  obtain ⟨ticks,result,hr,hPc,hWords,hMem,hIndices,hReals,hClock⟩:=
    reduction_trace backend power NV e b m B hk v M hv hM hDegree hb hm args rfl
      hNV hCount hVB hMB hA hC hO
      (by simpa only [hArgsMem] using hVWords) (by simpa only [hArgsMem] using hMWords)
  refine ⟨(reductionAssignments power).length+1+ticks,result,?_,hPc,?_,hWords,?_,?_,?_,by omega⟩
  · rw [execute_add,hArgsExec,Option.bind_some,hr]
  · exact cache_of_frame _ _ _ _ _ _ _ _ args result hArgsCache (fun i hi=>hIndices i (by omega))
  · intro x hx
    rw [hMem x hx,hArgsMem]
  · intro i hi
    exact (hIndices i (by omega)).trans
      (prepared_index _ _ _ _ _ _ _ (by simp [reductionAssignments,destination];omega))
  · intro i hi
    exact (hReals i hi).trans (congrFun (prepared_registers backend power 0 1 (reductionAssignments power) s) i)

end NLABrentKungInverseRepresentativeInitialization
end
