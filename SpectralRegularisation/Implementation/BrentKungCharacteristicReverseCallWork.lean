module

public import SpectralRegularisation.Implementation.BrentKungCharacteristicExpCallWork

@[expose] public section

noncomputable section
namespace NLABrentKungCharacteristicReverseCall
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungCharacteristicProgram NLABrentKungCharacteristicSetup NLABrentKungCharacteristicArguments
  NLABrentKungCharacteristicGeometry NLABrentKungTraceExponentialAlgebra NLANewtonReciprocal

theorem reverse_call (backend : UniformBackend) (radix e source mbase B : ℕ) (p M : Polynomial ℂ)
    (initial : MachineState) (hpc : initial.pc=address backend radix 9)
    (hCache : Cache backend radix e source mbase B initial)
    (hEnd : initial.indices 5018=workspaceEnd backend radix e B)
    (hWords : ∀ i<e+1,readComplex initial.memory (reciprocalBase backend radix e B) i=
      (PowerSeries.trunc (e+1) (NLAFormalLogExp.expOf (tracePrefix e M p : PowerSeries ℂ))).coeff i) :
    ∃ final,execute (characteristicProgram backend radix) (11*(e+1)+14) initial=some final ∧
      final.pc=address backend radix 11 ∧ Cache backend radix e source mbase B final ∧
      final.indices 12025=workspaceEnd backend radix e B ∧
      (∀ i<e+1,readComplex final.memory (integratedBase backend radix e B) i=(characteristicFromTraces e M p).coeff i) ∧
      (∀ x,x < integratedBase backend radix e B ∨ reciprocalBase backend radix e B≤x →
        final.memory x=initial.memory x) ∧
      (∀ r,12052≤r → final.indices r=initial.indices r) ∧
      (∀ r,32≤r → final.registers r=initial.registers r) := by
  let args := prepared backend radix 9 10 reverseAssignments initial
  have hArgs : execute (characteristicProgram backend radix) 6 initial=some args :=
    setup_execution backend radix 9 10 reverseAssignments (by decide) rfl initial hpc
  obtain ⟨h0,h15,h16,h25⟩ := reverse_values backend radix e source mbase B initial hCache hEnd
  have hMemory : args.memory=initial.memory := prepared_memory backend radix 9 10 reverseAssignments initial
  have hWindow (r : ℕ) (hlo : 12000≤r) (hhi : r≤12024) : args.indices r=initial.indices r :=
    prepared_index backend radix 9 10 r reverseAssignments initial
      (by simp [reverseAssignments,NLANaturalIndexCode.destination];omega)
  have hArgsCache : Cache backend radix e source mbase B args :=
    ⟨⟨(hWindow _ (by decide) (by decide)).trans hCache.degree,
       (hWindow _ (by decide) (by decide)).trans hCache.sourceBase,
       (hWindow _ (by decide) (by decide)).trans hCache.modulusBase,
       (hWindow _ (by decide) (by decide)).trans hCache.workspace⟩,
     (hWindow _ (by decide) (by decide)).trans hCache.tracePointer,
     (hWindow _ (by decide) (by decide)).trans hCache.integratedPointer,
     (hWindow _ (by decide) (by decide)).trans hCache.count,
     (hWindow _ (by decide) (by decide)).trans hCache.reciprocalPointer,
     (hWindow _ (by decide) (by decide)).trans hCache.expPointer⟩
  have hSeparate : Disjoint
      (Set.Ico (reciprocalBase backend radix e B) (reciprocalBase backend radix e B+2*(e+1)))
      (Set.Ico (integratedBase backend radix e B) (integratedBase backend radix e B+2*(e+1))) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hBoundary := integration_end backend radix e B
    simp only [Set.mem_Ico] at hx hy
    omega
  obtain ⟨result,hRun,hHalt,hPc,hOutput⟩ :=
    NLAPolynomialReverseMachine.reverseProgram_correct (e+1) (reciprocalBase backend radix e B)
      (integratedBase backend radix e B)
      (PowerSeries.trunc (e+1) (NLAFormalLogExp.expOf (tracePrefix e M p : PowerSeries ℂ)))
      {args with pc:=0} hSeparate rfl h0 h15 h16 (by simpa only [hMemory] using hWords)
  let final := callResult backend radix 10 11 result
  have hCall : execute (characteristicProgram backend radix) (11*(e+1)+8) args=some final :=
    execute_call backend radix 10 11 NLAPolynomialReverseMachine.reverseProgram (by decide) rfl
      args result rfl (11*(e+1)+7) hRun hHalt
  have hFull : execute (characteristicProgram backend radix) (11*(e+1)+14) initial=some final := by
    rw [show 11*(e+1)+14=6+(11*(e+1)+8) by omega,execute_add,hArgs,Option.bind_some,hCall]
  refine ⟨final,hFull,rfl,?_,?_,?_,?_,?_,?_⟩
  · exact hArgsCache.transfer backend radix e source mbase B (by intro r hr;exact hOutput.indices r (by omega))
  · exact (hOutput.indices 12025 (by decide)).trans h25
  · intro i hi
    change readComplex result.memory (integratedBase backend radix e B) i=_
    have h := hOutput.coefficients i hi
    rw [truncate_coeff_below _ _ _ hi] at h
    simpa only [Nat.add_sub_cancel,characteristicFromTraces] using h
  · intro x hx
    exact (hOutput.memory x (by simpa only [reciprocalBase] using hx)).trans (congrFun hMemory x)
  · intro r hr
    exact (hOutput.indices r (by omega)).trans
      (prepared_index backend radix 9 10 r reverseAssignments initial
        (by simp [reverseAssignments,NLANaturalIndexCode.destination];omega))
  · intro r hr
    exact (hOutput.registers r (by omega)).trans
      (congrFun (prepared_registers backend radix 9 10 reverseAssignments initial) r)

end NLABrentKungCharacteristicReverseCall
