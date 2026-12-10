module

public import SpectralRegularisation.Implementation.BrentKungRawSaturationDataWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawSaturationInitialization
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLANaturalIndexCode
  NLABrentKungRawSaturationProgram NLABrentKungRawSaturationSetup
  NLABrentKungRawSaturationPowerCall NLABrentKungRawPowerGeometry

/-- Ordinary raw coefficients determine the monic table, true degree,
original-degree power residue and the complete next arena before GCD. -/
theorem initial_prefix (power NW NV wbase vbase B : ℕ) (hk : 2 ≤ 2^power)
    (W v : Polynomial ℂ) (hW : W≠0) (hWSupport : W.degree < (NW : WithBot ℕ))
    (hVSupport : v.degree < (NV : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B)
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs NW NV wbase vbase B initial)
    (hWWords : ∀ i < NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i < NV,readComplex initial.memory vbase i=v.coeff i) :
    ∃ ticks final,execute (saturationProgram power) ticks initial=some final ∧
      final.pc=address power 2 ∧ Inputs NW NV wbase vbase B final ∧
      final.indices 0=W.natDegree ∧ final.indices 16=powerArena (2^power) NW NV W.natDegree B ∧
      final.indices 17=workspaceEnd (2^power) NW NV W.natDegree B ∧
      final.indices 18=B ∧ final.indices 19=W.natDegree+1 ∧
      (∀ i < W.natDegree+1,readComplex final.memory B i=(normalizedModulus W).coeff i) ∧
      (∀ i < W.natDegree,readComplex final.memory (powerArena (2^power) NW NV W.natDegree B) i=
        (v^(W.natDegree+1)%normalizedModulus W).coeff i) ∧
      (∀ x,x < B ∨ workspaceEnd (2^power) NW NV W.natDegree B ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,27200 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,32 ≤ i → final.registers i=initial.registers i) ∧
      ticks ≤ powerAssignments.length+1+NLABrentKungRawPowerRuntime.rawClock (2^power) NW NV W.natDegree+1 := by
  let args:=prepared power 0 1 powerAssignments initial
  have hArgsRun:=setup_execution power 0 1 powerAssignments (by decide) rfl initial
    (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
  have hArgsMem : args.memory=initial.memory:=prepared_memory _ _ _ _ _
  obtain ⟨hNW,hNV,hWB,hVB,hB⟩:=power_values NW NV wbase vbase B {initial with pc:=0}
    (inputs_of_frame _ _ _ _ _ initial _ hInput (by intro i hi hu;rfl))
  have hArgsInput : Inputs NW NV wbase vbase B args :=
    inputs_of_frame _ _ _ _ _ initial _ hInput (fun i hi hu=>prepared_index _ _ _ _ _ _
      (by simp [powerAssignments,destination];omega))
  obtain ⟨ticks,final,hr,hPc,hDegree,hBase,hEnd,hMB,hCount,hModulus,hWords,hMemory,hIndices,hReals,hClock⟩:=
    power_trace power NW NV wbase vbase B hk W v hW hWSupport hVSupport hWBefore hVBefore args rfl
      ⟨hNW,hNV,hWB,hVB,hB⟩ (by simpa only [hArgsMem] using hWWords) (by simpa only [hArgsMem] using hVWords)
  refine ⟨powerAssignments.length+1+ticks,final,?_,hPc,?_,hDegree,hBase,hEnd,hMB,hCount,hModulus,hWords,?_,?_,?_,by omega⟩
  · rw [execute_add,hArgsRun,Option.bind_some,hr]
  · exact inputs_of_frame _ _ _ _ _ args final hArgsInput (fun i hi hu=>hIndices i (by omega))
  · intro x hx
    rw [hMemory x hx,hArgsMem]
  · intro i hi
    exact (hIndices i (by omega)).trans (prepared_index _ _ _ _ _ _
      (by simp [powerAssignments,destination];omega))
  · intro i hi
    exact (hReals i hi).trans (congrFun (prepared_registers power 0 1 powerAssignments initial) i)

end NLABrentKungRawSaturationInitialization
end
