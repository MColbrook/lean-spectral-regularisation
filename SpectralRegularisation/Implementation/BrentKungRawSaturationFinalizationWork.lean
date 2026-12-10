module

public import SpectralRegularisation.Implementation.BrentKungRawSaturationNormalizationCallWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawSaturationFinalization
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLANaturalIndexCode
  NLABrentKungRawSaturationProgram NLABrentKungRawSaturationSetup
  NLABrentKungRawSaturationNormalizationCall

theorem finish_values (s : MachineState) :
    (run finishAssignments s).indices 0=s.indices 16 ∧
    (run finishAssignments s).indices 16=s.indices 27108 ∧
    (run finishAssignments s).indices 17=s.indices 27110 ∧
    (run finishAssignments s).indices 18=s.indices 27004 := by
  simp [finishAssignments,run,applyAssignment,value,destination]

/-- The quotient's own returned P/wb metadata computes its pointer and next
arena. The actual scan produces degree/count, and every return is charged. -/
theorem finalization_trace (power P wb B : ℕ) (p : Polynomial ℂ) (hp : p.Monic)
    (hSupport : p.degree < (P : WithBot ℕ)) (s : MachineState)
    (hpc : s.pc=address power 6) (hP : s.indices 1024=P) (hWb : s.indices 1026=wb)
    (hB : s.indices 27004=B)
    (hWords : ∀ i < P,readComplex s.memory (wb+2*P) i=p.coeff i) :
    ∃ ticks final,execute (saturationProgram power) ticks s=some final ∧
      Halted (saturationProgram power) final ∧ final.pc=address power 9 ∧
      final.indices 0=p.natDegree+1 ∧ final.indices 1=p.natDegree ∧
      final.indices 16=wb+2*P ∧
      final.indices 17=wb+10*P+NLAToomRootExecution.scratchWords (2^power) P ∧
      final.indices 18=B ∧ final.indices 0 ≤ P ∧
      (∀ i < p.natDegree+1,readComplex final.memory (wb+2*P) i=p.coeff i) ∧
      (∀ x,x < wb+2*P ∨ wb+2*P+2*(p.natDegree+1) ≤ x → final.memory x=s.memory x) ∧
      (∀ i,27000 ≤ i → i ≤ 27107 → final.indices i=s.indices i) ∧
      (∀ i,27200 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,10 ≤ i → final.registers i=s.registers i) ∧
      ticks ≤ 30*P+(normalizationAssignments power).length+finishAssignments.length+21 := by
  let args:=prepared power 6 7 (normalizationAssignments power) s
  have hArgsRun:=setup_execution power 6 7 (normalizationAssignments power) (by decide) rfl s hpc
  have hArgsMem : args.memory=s.memory:=prepared_memory _ _ _ _ _
  obtain ⟨hCount,hBase,hPointer,hSavedP,hFront⟩:=normalization_values power P wb {s with pc:=0} hP hWb
  obtain ⟨tn,normalized,hNormRun,hNormPc,hDegree,hTrueCount,hCountLe,hNormBase,hNormWords,hNormMemory,hNormIndices,hNormReals,hNormClock⟩:=
    normalization_trace power P (wb+2*P) p hp hSupport args rfl hCount hBase
      (by simpa only [hArgsMem] using hWords)
  have hPointerN : normalized.indices 27108=wb+2*P := (hNormIndices _ (by decide) (by decide)).trans hPointer
  have hFrontN : normalized.indices 27110=wb+10*P+NLAToomRootExecution.scratchWords (2^power) P :=
    (hNormIndices _ (by decide) (by decide)).trans hFront
  have hBN : normalized.indices 27004=B :=
    (hNormIndices _ (by decide) (by decide)).trans ((prepared_index _ _ _ _ _ _
      (by simp [normalizationAssignments,destination])).trans hB)
  let final:=prepared power 8 9 finishAssignments normalized
  have hFinishRun:=setup_execution power 8 9 finishAssignments (by decide) rfl normalized hNormPc
  have hFinalMemory : final.memory=normalized.memory:=prepared_memory _ _ _ _ _
  obtain ⟨hFC,hFP,hFF,hFB⟩:=finish_values {normalized with pc:=0}
  have hFinalCount : final.indices 0=p.natDegree+1:=hFC.trans hTrueCount
  refine ⟨(normalizationAssignments power).length+1+tn+(finishAssignments.length+1),final,?_,
    root_halted power final rfl,rfl,hFinalCount,?_,hFP.trans hPointerN,hFF.trans hFrontN,hFB.trans hBN,
    by change normalized.indices 16 ≤ P;exact hCountLe,?_,?_,?_,?_,?_,by omega⟩
  · rw [execute_add,execute_add,hArgsRun,Option.bind_some,hNormRun,Option.bind_some,hFinishRun]
  · exact (prepared_index _ _ _ _ _ _ (by simp [finishAssignments,destination])).trans hDegree
  · simpa only [hFinalMemory] using hNormWords
  · intro x hx
    rw [hFinalMemory,hNormMemory x hx,hArgsMem]
  · intro i hi hu
    exact (prepared_index _ _ _ _ _ _ (by simp [finishAssignments,destination];omega)).trans
      ((hNormIndices i (by omega) (by omega)).trans (prepared_index _ _ _ _ _ _
        (by simp [normalizationAssignments,destination];omega)))
  · intro i hi
    exact (prepared_index _ _ _ _ _ _ (by simp [finishAssignments,destination];omega)).trans
      ((hNormIndices i (by omega) (by omega)).trans (prepared_index _ _ _ _ _ _
        (by simp [normalizationAssignments,destination];omega)))
  · intro i hi
    exact (congrFun (prepared_registers power 8 9 finishAssignments normalized) i).trans
      ((hNormReals i hi).trans (congrFun (prepared_registers power 6 7 (normalizationAssignments power) s) i))

end NLABrentKungRawSaturationFinalization
end
