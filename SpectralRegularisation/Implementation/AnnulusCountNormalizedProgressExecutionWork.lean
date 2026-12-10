module

/- Proof-only supplementary endpoint; unchanged previously frozen actual code. -/
/- Attributed transport of ROOT frozen raw-input Execution proof to the
   separately named count-normalized program. No source roots, physical-slot
   selector, successful trace or cost certificate is added as an input.
   Original geometry and polynomial-query proofs have zero duplicate credit. -/
/- One finite program from ordinary raw polynomial coefficient words to the
   actual counted-circle, large-cluster or loaded thin-shell alternative.
   The target counts g/h are ordinary protected metadata; a separate parameter
   prefix computes them. Roots, endpoint arrays, psi and positive-start promises
   are all derived in this theorem, never supplied as runtime inputs. -/
public import SpectralRegularisation.Implementation.AnnulusCountNormalizedQueryProgressWork
public import SpectralRegularisation.Implementation.AnnulusMidpointExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusCountNormalizedProgressExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAAnnulusCountNormalizedProgram NLAAnnulusCountNormalizedFromQuery NLAAnnulusCountNormalizedQueryProgress NLAAnnulusCountNormalizedOutcome
  NLARootRadiusEndpointContract NLARootRadiusEndpoints
open scoped BigOperators

theorem triageProgram_correct (radix m B source arena g h : ℕ) (hRadix : 2 ≤ radix) (hm : 2 ≤ m)
    (hg : 1 ≤ g) (hgh : g ≤ h) (hhm : h < m)
    (p : ℂ[X]) (c : ℂ) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) (hCenter : ‖c‖ ≤ 16)
    (hSeparate : source+2*(m+1) ≤ arena) (initial : MachineState) (hpc : initial.pc=0)
    (hCount : initial.indices 0=m+1) (hSource : initial.indices 15=source)
    (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hG : initial.indices 4401=g) (hH : initial.indices 4402=h)
    (hCenterWords : (⟨initial.registers 0,initial.registers 1⟩ : ℂ)=c)
    (hWords : ∀ i < m+1, readComplex initial.memory source i=p.coeff i) :
    let out := NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))
    ∃ roots : Fin m → ℂ, p=∏ i, (X-C (roots i)) ∧
      Monotone (fun i => ‖roots i-c‖) ∧ (∀ i, ‖roots i‖ ≤ 1) ∧
    ∃ ticks final, execute (triageProgram radix) ticks initial=some final ∧
      Halted (triageProgram radix) final ∧ final.pc=address radix 5 ∧
      ticks ≤ NLAReadOnlyRadiiSetup.clock radix m B+13*Nat.clog 2 (B+4)+11*m+9*(h+1-g)+96 ∧
      final.indices 15=out.leftBase ∧ final.indices 16=out.rightBase ∧
      NLAAnnulusQuerySetup.Cache m source arena B out.leftBase out.rightBase final ∧
      (⟨final.registers 4600,final.registers 4601⟩ : ℂ)=c ∧
      (∀ i : Fin m, EndpointSpec m B ‖roots i-c‖
        (final.memory (out.leftBase+i.val)) (final.memory (out.rightBase+i.val))) ∧
      Monotone (fun i : Fin m => final.memory (out.leftBase+i.val)) ∧
      Monotone (fun i : Fin m => final.memory (out.rightBase+i.val)) ∧
      (∀ i < m+1, readComplex final.memory source i=p.coeff i) ∧
      (∀ x, x < arena ∨ NLAReadOnlyRadiiSetup.workspaceEnd radix m B arena ≤ x →
        final.memory x=initial.memory x) ∧
      (∀ i, (4210 ≤ i ∧ i < 4600) ∨ 4620 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i, 252 ≤ i → i≠4600 → i≠4601 → final.registers i=initial.registers i) ∧
      GeometricOutcome m B g h (fun i => ‖roots i-c‖) (max (1+‖c‖) (4*threshold B)) final ∧
      (final.indices 3=0 → 0<final.memory (out.leftBase+(g-1))) := by
  let start : MachineState := {initial with pc:=0}
  obtain ⟨roots,hFactor,hOrder,hRoots,queryTicks,result,k,j,hQuery,hQueryHalt,hQueryPc,hQueryClock,
      hKM,hJK,hN,hK,hJ,hLeft,hRight,hCache,hR0,hR1,hCenterResult,hSpec,hMonoL,hMonoU,
      hLower,hUpper,hSplit,hCounted,hZero,hOriginal,hMemory,hIndices,hReals,hValue,hPos,hSmall,hMargin0,hMargin1⟩ :=
    NLAAnnulusMidpointExecution.midpointQueryProgram_correct radix m B source arena hRadix hm p c
      hMonic hDegree hDisk hCenter hSeparate start rfl hCount hSource hArena hB hCenterWords hWords
  let afterQuery := returned radix 0 result
  have heQuery : execute (triageProgram radix) (queryTicks+1) initial=some afterQuery :=
    execute_call radix 0 (NLAAnnulusMidpointProgram.midpointQueryProgram radix) (by decide) (by decide)
      rfl initial result (by simpa [address,blockLengths] using hpc) queryTicks hQuery hQueryHalt
  have hGQuery : afterQuery.indices 4401=g :=
    (hIndices 4401 (Or.inl ⟨by decide,by decide⟩)).trans hG
  have hHQuery : afterQuery.indices 4402=h :=
    (hIndices 4402 (Or.inl ⟨by decide,by decide⟩)).trans hH
  obtain ⟨tailTicks,final,hTail,hFinalHalt,hFinalPc,hTailClock,hFinalMemoryRaw,hFinalLeft,hFinalRight,
      hFinalIndices,hFinalReals,hOutcome,hProgress⟩ :=
    triage_from_query_progress radix m B g h _ _ k j hm hg hgh hhm hKM hJK roots c hRoots
      afterQuery rfl hN hK hGQuery hHQuery hCache.zero hLeft hRight
      hSpec hMonoL hMonoU hLower hUpper hSplit hZero hValue
  have hFinalMemory : final.memory=result.memory := hFinalMemoryRaw
  refine ⟨roots,hFactor,hOrder,hRoots,queryTicks+1+tailTicks,final,?_,hFinalHalt,hFinalPc,
    by omega,hFinalLeft,hFinalRight,?_,?_,?_,?_,?_,?_,?_,?_,?_,hOutcome,hProgress⟩
  · rw [execute_add,heQuery,Option.bind_some]
    exact hTail
  · exact NLAAnnulusQuerySetup.Cache.transfer m source arena B _ _ hCache
      (by intro i hi;exact hFinalIndices i (by omega))
  · rw [hFinalReals 4600 (by decide),hFinalReals 4601 (by decide)]
    exact hCenterResult
  · simpa only [hFinalMemory] using hSpec
  · simpa only [hFinalMemory] using hMonoL
  · simpa only [hFinalMemory] using hMonoU
  · simpa only [hFinalMemory] using hOriginal
  · intro x hx
    exact (congrFun hFinalMemory x).trans (hMemory x hx)
  · intro i hi
    exact (hFinalIndices i (by rcases hi with hi|hi <;> omega)).trans (hIndices i hi)
  · intro i hi h4600 h4601
    exact (hFinalReals i (by omega)).trans (hReals i hi h4600 h4601)

end NLAAnnulusCountNormalizedProgressExecution
end
