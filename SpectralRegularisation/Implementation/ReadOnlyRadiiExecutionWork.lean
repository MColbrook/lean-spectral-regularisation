module

/- One actual copy/query/restore execution. No intermediate polynomial,
   interval array, execution trace or allocated child layout is supplied. -/
public import SpectralRegularisation.Implementation.ReadOnlyRadiiFramesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace NLAReadOnlyRadiiExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLAReadOnlyRadiiProgram NLAReadOnlyRadiiSetup NLAReadOnlyRadiiFrames
  NLARootRadiusEndpointContract NLARootRadiusNumerics NLARootRadiusEndpoints
open scoped BigOperators

theorem readOnlyRadiiProgram_correct (radix m B source arena : ℕ) (hRadix : 2 ≤ radix) (hm : 2 ≤ m)
    (p : ℂ[X]) (roots : Fin m → ℂ) (c : ℂ) (hFactor : p=∏ i, (X-C (roots i)))
    (hOrder : Monotone (fun i => ‖roots i-c‖)) (hRoots : ∀ i, ‖roots i‖ ≤ 1) (hCenter : ‖c‖ ≤ 16)
    (hSeparate : source+2*(m+1) ≤ arena) (initial : MachineState) (hpc : initial.pc=0)
    (hCount : initial.indices 0=m+1) (hSource : initial.indices 15=source)
    (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hCenterWords : (⟨initial.registers 0,initial.registers 1⟩:ℂ)=c)
    (hWords : ∀ i < m+1, readComplex initial.memory source i=p.coeff i) :
    let out := NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))
    ∃ ticks final, execute (readOnlyRadiiProgram radix) ticks initial=some final ∧
      Halted (readOnlyRadiiProgram radix) final ∧ final.pc=address radix 5 ∧
      final.indices 0=m+1 ∧ final.indices 15=source ∧ final.indices 17=arena ∧ final.indices 197=B ∧
      (⟨final.registers 0,final.registers 1⟩:ℂ)=c ∧
      (∀ i < m+1, readComplex final.memory source i=p.coeff i) ∧
      final.indices 3518=out.leftBase ∧ final.indices 3519=out.rightBase ∧ final.indices 3520=out.workBase ∧
      (∀ i < NLARootZeroSplit.zeroCount (fun j => roots j-c), final.memory (out.leftBase+i)=0 ∧
        final.memory (out.rightBase+i)=(1+relativeRadiusError m)*threshold B) ∧
      (∀ i : Fin m, EndpointSpec m B ‖roots i-c‖
        (final.memory (out.leftBase+i.val)) (final.memory (out.rightBase+i.val))) ∧
      Monotone (fun i : Fin m => final.memory (out.leftBase+i.val)) ∧
      Monotone (fun i : Fin m => final.memory (out.rightBase+i.val)) ∧
      (∃ cut ≤ m,
        (∀ i < cut, final.memory (out.leftBase+i)=0 ∧
          final.memory (out.rightBase+i)=(1+relativeRadiusError m)*threshold B) ∧
        (∀ i, cut ≤ i → i < m → 0 < final.memory (out.leftBase+i) ∧
          final.memory (out.rightBase+i)/final.memory (out.leftBase+i) ≤ 1+4*relativeRadiusError m)) ∧
      (∀ x, x < arena ∨ workspaceEnd radix m B arena ≤ x → final.memory x=initial.memory x) ∧
      (∀ r, 4210 ≤ r → final.indices r=initial.indices r) ∧
      (∀ r, 252 ≤ r → final.registers r=initial.registers r) ∧ ticks ≤ clock radix m B := by
  let cached := returned radix 0 (cacheResult initial)
  obtain ⟨hcRun,hcHalt,hcPc⟩ := cacheProgram_correct {initial with pc:=0} rfl
  have hCacheRun : execute (readOnlyRadiiProgram radix) 15 initial=some cached :=
    execute_call radix 0 cacheProgram (by decide) rfl initial (cacheResult initial)
      (by simpa [address] using hpc) 14 hcRun hcHalt
  obtain ⟨hc0,hc1,hc2,hc3,hc4,hc5,hc6,hc7,hc8,hcCount,hcCopyN,hcCopySource,hcCopyDest⟩ :=
    cache_values (m+1) source arena B initial hCount hSource hArena hB
  have hMemoryC : cached.memory=initial.memory := cache_memory initial
  have hCache : Caches (m+1) source arena B c cached :=
    Caches.transfer _ _ _ _ _ (cache_correct (m+1) source arena B c initial hCount hSource hArena hB hCenterWords)
      (by intro r hr hu;rfl) (by intro r hr hu;rfl)
  obtain ⟨tp,copyResult,hpRun,hpHalt,hpPc,hpOut,hpTime⟩ :=
    NLAPolynomialPadCopy.padCopyProgram_correct (m+1) (m+1) source arena p le_rfl
      (Or.inr (Or.inr hSeparate)) {cached with pc:=0} rfl hcCount hcCopyN hcCopySource hcCopyDest
      (by intro i hi;rw [hMemoryC];exact hWords i hi)
  let afterCopy := returned radix 1 copyResult
  have hCopyRun : execute (readOnlyRadiiProgram radix) (tp+1) cached=some afterCopy :=
    execute_call radix 1 NLAPolynomialPadCopy.padCopyProgram (by decide) rfl cached copyResult rfl tp hpRun hpHalt
  have hCacheP : Caches (m+1) source arena B c afterCopy :=
    Caches.transfer _ _ _ _ _ hCache (by intro r hr hu;exact hpOut.indices r (by omega))
      (by intro r hr hu;exact hpOut.registers r (by omega))
  let queryRaw := centerResult queryAssignments afterCopy
  obtain ⟨hqRun,hqHalt,hqPc⟩ := centerProgram_correct queryAssignments {afterCopy with pc:=0} rfl
  let queried := returned radix 2 queryRaw
  have hQueryRun : execute (readOnlyRadiiProgram radix) 7 afterCopy=some queried :=
    execute_call radix 2 (centerProgram queryAssignments) (by decide) rfl afterCopy queryRaw rfl 6 hqRun hqHalt
  obtain ⟨hNQ,hSourceQ,hArenaQ,hBQ,hCenterQ⟩ := query_arguments (m+1) source arena B c afterCopy hCacheP
  have hQueryMemory : queried.memory=copyResult.memory := center_memory queryAssignments afterCopy
  have hQueryWords : ∀ i < m+1, readComplex queried.memory arena i=p.coeff i := by
    intro i hi
    rw [hQueryMemory]
    exact copied_coefficients (m+1) source arena p {cached with pc:=0} copyResult hpOut i hi
  have hCacheQ : Caches (m+1) source arena B c queried :=
    Caches.transfer _ _ _ _ _ (cache_query (m+1) source arena B c afterCopy hCacheP)
      (by intro r hr hu;rfl) (by intro r hr hu;rfl)
  obtain ⟨tt,tResult,htRun,htHalt,htPc,hLeft,hRight,hWork,hZero,hSpec,hMonoL,hMonoU,hCut,hMemoryT,hIndicesT,hRegistersT,hTimeT⟩ :=
    NLATranslatedRadiiExecution.translatedRadiiProgram_correct radix m B arena (arena+2*(m+1)) hRadix hm
      p roots c hFactor hOrder hRoots hCenter le_rfl {queried with pc:=0} rfl
      hNQ hSourceQ hArenaQ hBQ hCenterQ hQueryWords
  let afterTranslated := returned radix 3 tResult
  have hTranslatedRun : execute (readOnlyRadiiProgram radix) (tt+1) queried=some afterTranslated :=
    execute_call radix 3 (NLATranslatedRadiiProgram.translatedRadiiProgram radix) (by decide) rfl queried tResult rfl tt htRun htHalt
  have hCacheT : Caches (m+1) source arena B c afterTranslated :=
    Caches.transfer _ _ _ _ _ hCacheQ (by intro r hr hu;exact hIndicesT r (by omega))
      (by intro r hr hu;exact hRegistersT r (by omega))
  let restoreRaw := centerResult restoreAssignments afterTranslated
  obtain ⟨hrRun,hrHalt,hrPc⟩ := centerProgram_correct restoreAssignments {afterTranslated with pc:=0} rfl
  let final := returned radix 4 restoreRaw
  have hRestoreRun : execute (readOnlyRadiiProgram radix) 7 afterTranslated=some final :=
    execute_call radix 4 (centerProgram restoreAssignments) (by decide) rfl afterTranslated restoreRaw rfl 6 hrRun hrHalt
  obtain ⟨hNFinal,hSourceFinal,hArenaFinal,hBFinal,hCenterFinal⟩ :=
    restore_arguments (m+1) source arena B c afterTranslated hCacheT
  have hMemoryFinal : final.memory=tResult.memory := center_memory restoreAssignments afterTranslated
  have hTrace : execute (readOnlyRadiiProgram radix) (15+((tp+1)+(7+((tt+1)+7)))) initial=some final := by
    rw [execute_add,hCacheRun,Option.bind_some,execute_add,hCopyRun,Option.bind_some,
      execute_add,hQueryRun,Option.bind_some,execute_add,hTranslatedRun,Option.bind_some,hRestoreRun]
  have hMemory : ∀ x, x < arena ∨ workspaceEnd radix m B arena ≤ x → final.memory x=initial.memory x := by
    intro x hx
    have hSourceOut : x < arena ∨ arena+2*(m+1) ≤ x := by
      rcases hx with h|h
      · exact Or.inl h
      · exact Or.inr ((query_arena_le_workspace radix m B arena).trans h)
    have hArenaOut : x < arena+2*(m+1) ∨
        NLATranslatedRadiiSetup.workspaceEnd radix m B (arena+2*(m+1)) ≤ x := by
      rcases hx with h|h
      · exact Or.inl (h.trans_le (Nat.le_add_right arena (2*(m+1))))
      · exact Or.inr h
    have hT := hMemoryT x hSourceOut hArenaOut
    rw [hQueryMemory] at hT
    exact (congrFun hMemoryFinal x).trans (hT.trans ((hpOut.memory x hSourceOut).trans (congrFun hMemoryC x)))
  have hOriginal : ∀ i < m+1, readComplex final.memory source i=p.coeff i := by
    intro i hi
    exact (low_source_words initial final hSeparate (by intro x hx;exact hMemory x (Or.inl hx)) i hi).trans (hWords i hi)
  refine ⟨15+((tp+1)+(7+((tt+1)+7))),final,hTrace,program_halted radix final rfl,rfl,
    hNFinal,hSourceFinal,hArenaFinal,hBFinal,hCenterFinal,hOriginal,?_,?_,?_,?_,?_,?_,?_,?_,hMemory,?_,?_,?_⟩
  · exact (center_index_outside restoreAssignments afterTranslated 3518 (by simp [restoreAssignments,destination])).trans hLeft
  · exact (center_index_outside restoreAssignments afterTranslated 3519 (by simp [restoreAssignments,destination])).trans hRight
  · exact (center_index_outside restoreAssignments afterTranslated 3520 (by simp [restoreAssignments,destination])).trans hWork
  · simpa only [hMemoryFinal] using hZero
  · simpa only [hMemoryFinal] using hSpec
  · simpa only [hMemoryFinal] using hMonoL
  · simpa only [hMemoryFinal] using hMonoU
  · simpa only [hMemoryFinal] using hCut
  · intro r hr
    have hF := center_index_outside restoreAssignments afterTranslated r (by simp [restoreAssignments,destination];omega)
    have hQ := center_index_outside queryAssignments afterCopy r (by simp [queryAssignments,destination];omega)
    exact hF.trans ((hIndicesT r (by omega)).trans (hQ.trans ((hpOut.indices r (by omega)).trans (cache_high_indices initial r hr))))
  · intro r hr
    have hF := (center_registers restoreAssignments afterTranslated).2.2 r (by omega)
    have hQ := (center_registers queryAssignments afterCopy).2.2 r (by omega)
    exact hF.trans ((hRegistersT r (by omega)).trans (hQ.trans ((hpOut.registers r (by omega)).trans (cache_high_registers initial r hr))))
  · unfold clock
    omega

end NLAReadOnlyRadiiExecution
end
