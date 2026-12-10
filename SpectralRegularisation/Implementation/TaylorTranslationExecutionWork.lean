module

/- Complete in-place fast Taylor translation from original coefficient words
   and the two ordinary center registers. Every child trace, factorial,
   exponential coefficient and address is computed by the fixed program. -/
public import SpectralRegularisation.Implementation.TaylorTranslationSetupWork
public import SpectralRegularisation.Implementation.TaylorDescaleProgramWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace NLATaylorTranslationExecution
open Polynomial DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLATaylorTranslationProgram NLATaylorTranslationSetup NLATaylorConvolutionAlgebra

def clock (radix m : ℕ) : ℕ := NLAToomRootExecution.rootClock radix (m+1)+44*(m+1)+56

theorem translationProgram_correct (radix m source arena : ℕ) (hRadix : 2 ≤ radix)
    (p : ℂ[X]) (c : ℂ) (hDegree : p.natDegree ≤ m) (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=0) (hN : initial.indices 0=m+1)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hCenter : (⟨initial.registers 0,initial.registers 1⟩:ℂ)=c)
    (hWords : ∀ i < m+1, readComplex initial.memory source i=p.coeff i) :
    ∃ ticks final, execute (translationProgram radix) ticks initial=some final ∧
      Halted (translationProgram radix) final ∧ final.pc=address radix 7 ∧
      final.indices 0=m+1 ∧ final.indices 15=source ∧ final.indices 17=arena ∧
      (taylor c p).natDegree ≤ m ∧
      (∀ i < m+1, readComplex final.memory source i=(taylor c p).coeff i) ∧
      (∀ x, (x < source ∨ source+2*(m+1) ≤ x) →
        (x < arena ∨ workspaceEnd radix (m+1) arena ≤ x) → final.memory x=initial.memory x) ∧
      (∀ r, 3610 ≤ r → final.indices r=initial.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r=initial.registers r) ∧ ticks ≤ clock radix m := by
  let N := m+1
  let cached := returned radix 0 (cacheResult initial)
  obtain ⟨heCache,hhCache,hpcCache⟩ := cacheProgram_correct {initial with pc := 0} rfl
  have hCacheRun : execute (translationProgram radix) 16 initial=some cached :=
    execute_call radix 0 cacheProgram (by decide) rfl initial (cacheResult initial)
      (by simpa [address] using hpc) 15 heCache hhCache
  obtain ⟨hNCache,hSourceCache,hArenaCache,hZeroCache,hFCache,hGCache,hProductCache,hScratchCache,
      hCountCache,hInputCache,hFCached,hGCached⟩ := cache_values N source arena initial hN hSource hArena
  have hCenterCached : NLATaylorScalingMachine.center cached=c := (cache_center initial).trans hCenter
  obtain ⟨ts,sResult,heS,hhS,hpcS,hClockS,hCountS,hFS,hGS,hFWords,hGWords,hInputS,hMemoryS,hIndicesS,hRegistersS⟩ :=
    NLATaylorScalingProgram.scalingProgram_polynomial_correct m source arena (arena+2*N) p c
      hSeparate (by omega) {cached with pc := 0} rfl hCountCache hInputCache hFCached hGCached
      hCenterCached (by simpa only [show cached.memory=initial.memory from cache_memory initial] using hWords)
  let afterScale := returned radix 1 sResult
  have hScaleRun : execute (translationProgram radix) (ts+1) cached=some afterScale :=
    execute_call radix 1 NLATaylorScalingMachine.scalingProgram (by decide) rfl cached sResult rfl ts heS hhS
  let productArgs := prepared radix 2 productAssignments afterScale
  have hProductArgsRun : execute (translationProgram radix) 6 afterScale=some productArgs :=
    setup_execution radix 2 productAssignments (by decide) rfl afterScale rfl
  obtain ⟨hArgN,hArgF,hArgG,hArgProduct,hArgScratch⟩ := product_values N arena {afterScale with pc := 0}
    ((hIndicesS 3600 (by decide)).trans hNCache) ((hIndicesS 3603 (by decide)).trans hZeroCache)
    ((hIndicesS 3604 (by decide)).trans hFCache) ((hIndicesS 3605 (by decide)).trans hGCache)
    ((hIndicesS 3606 (by decide)).trans hProductCache) ((hIndicesS 3607 (by decide)).trans hScratchCache)
  have hProductMemory : productArgs.memory=sResult.memory := setup_memory radix 2 productAssignments afterScale
  obtain ⟨tp,pResult,heP,hhP,hpcP,hProduct,hMemoryP,hIndicesP,hRegistersP,hClockP⟩ :=
    NLAToomRootExecution.root_execution radix N arena (arena+2*N) (arena+4*N) hRadix (by dsimp [N];omega)
      (weightedReverse m p) (exponentialPrefix m c) (weightedReverse_degree m p) (exponentialPrefix_degree m c)
      (Or.inl (by omega)) (Or.inl (by omega)) {productArgs with pc := 0} rfl
      hArgN hArgF hArgG hArgProduct (hArgScratch.trans (by omega))
      (by intro i hi;rw [hProductMemory];exact hFWords i hi)
      (by intro i hi;rw [hProductMemory];exact hGWords i hi)
  let afterProduct := returned radix 3 pResult
  have hProductRun : execute (translationProgram radix) (tp+1) productArgs=some afterProduct :=
    execute_call radix 3 (NLAToomRootProgram.rootProgram radix) (by decide) rfl productArgs pResult rfl tp heP hhP
  have hCacheProduct (r : ℕ) (hr : 3600 ≤ r) : afterProduct.indices r=cached.indices r :=
    (hIndicesP r (by omega)).trans
      ((setup_cache_frame radix 2 productAssignments afterScale (Or.inl rfl) r hr).trans (hIndicesS r (by omega)))
  let descaleArgs := prepared radix 4 descaleAssignments afterProduct
  have hDescaleArgsRun : execute (translationProgram radix) 4 afterProduct=some descaleArgs :=
    setup_execution radix 4 descaleAssignments (by decide) rfl afterProduct rfl
  obtain ⟨hDescN,hDescSource,hDescOutput⟩ := descale_values N source arena {afterProduct with pc := 0}
    ((hCacheProduct 3600 (by decide)).trans hNCache) ((hCacheProduct 3603 (by decide)).trans hZeroCache)
    ((hCacheProduct 3601 (by decide)).trans hSourceCache) ((hCacheProduct 3606 (by decide)).trans hProductCache)
  have hDescaleMemory : descaleArgs.memory=pResult.memory := setup_memory radix 4 descaleAssignments afterProduct
  obtain ⟨td,dResult,heD,hhD,hpcD,hClockD,hCountD,hOutputD,hTaylor,hMemoryD,hIndicesD,hRegistersD⟩ :=
    NLATaylorDescaleProgram.descaleProgram_taylor_correct m (arena+4*N) source p c hDegree
      (Or.inr (by omega)) {descaleArgs with pc := 0} rfl hDescN hDescSource hDescOutput
      (by
        intro i hi
        rw [hDescaleMemory]
        exact hProduct i (by dsimp [N] at *;omega))
  let afterDescale := returned radix 5 dResult
  have hDescaleRun : execute (translationProgram radix) (td+1) descaleArgs=some afterDescale :=
    execute_call radix 5 NLATaylorDescaleMachine.descaleProgram (by decide) rfl descaleArgs dResult rfl td heD hhD
  have hCacheDescale (r : ℕ) (hr : 3600 ≤ r) : afterDescale.indices r=cached.indices r :=
    (hIndicesD r (by omega)).trans
      ((setup_cache_frame radix 4 descaleAssignments afterProduct (Or.inr (Or.inl rfl)) r hr).trans (hCacheProduct r hr))
  let final := prepared radix 6 restoreAssignments afterDescale
  have hRestoreRun : execute (translationProgram radix) 4 afterDescale=some final :=
    setup_execution radix 6 restoreAssignments (by decide) rfl afterDescale rfl
  obtain ⟨hFinalN,hFinalSource,hFinalArena⟩ := restore_values N source arena {afterDescale with pc := 0}
    ((hCacheDescale 3600 (by decide)).trans hNCache) ((hCacheDescale 3603 (by decide)).trans hZeroCache)
    ((hCacheDescale 3601 (by decide)).trans hSourceCache) ((hCacheDescale 3602 (by decide)).trans hArenaCache)
  have hFinalMemory : final.memory=dResult.memory := setup_memory radix 6 restoreAssignments afterDescale
  have hTrace : execute (translationProgram radix) (16+((ts+1)+(6+((tp+1)+(4+((td+1)+4)))))) initial=some final := by
    rw [execute_add,hCacheRun,Option.bind_some,execute_add,hScaleRun,Option.bind_some,
      execute_add,hProductArgsRun,Option.bind_some,execute_add,hProductRun,Option.bind_some,
      execute_add,hDescaleArgsRun,Option.bind_some,execute_add,hDescaleRun,Option.bind_some,hRestoreRun]
  have hFrame (x : ℕ) (hSourceOut : x < source ∨ source+2*N ≤ x)
      (hArenaOut : x < arena ∨ workspaceEnd radix N arena ≤ x) : final.memory x=initial.memory x := by
    have hEnd : arena+8*N+NLAToomRootExecution.scratchWords radix N ≤ x ∨ x < arena := by
      simpa only [workspaceEnd,or_comm] using hArenaOut
    have hProductOut : x < arena+4*N ∨ arena+4*N+4*N+NLAToomRootExecution.scratchWords radix N ≤ x := by
      clear * - hEnd
      omega
    have hFOut : x < arena ∨ arena+2*N ≤ x := by
      clear * - hEnd
      omega
    have hGOut : x < arena+2*N ∨ arena+2*N+2*N ≤ x := by
      clear * - hEnd
      omega
    exact (congrFun hFinalMemory x).trans ((hMemoryD x hSourceOut).trans
      ((congrFun hDescaleMemory x).trans ((hMemoryP x hProductOut).trans
      ((congrFun hProductMemory x).trans ((hMemoryS x hFOut hGOut).trans (congrFun (cache_memory initial) x))))))
  refine ⟨16+((ts+1)+(6+((tp+1)+(4+((td+1)+4))))),final,hTrace,program_halted radix final rfl,rfl,
    hFinalN,hFinalSource,hFinalArena,by simpa only [Polynomial.natDegree_taylor] using hDegree,
    ?_,hFrame,?_,?_,?_⟩
  · intro i hi
    rw [hFinalMemory]
    exact hTaylor i hi
  · intro r hr
    exact (setup_cache_frame radix 6 restoreAssignments afterDescale (Or.inr (Or.inr rfl)) r (by omega)).trans
      ((hCacheDescale r (by omega)).trans (cache_high_indices initial r hr))
  · intro r hr
    exact (congrFun (setup_registers radix 6 restoreAssignments afterDescale) r).trans
      ((hRegistersD r (by omega)).trans ((congrFun (setup_registers radix 4 descaleAssignments afterProduct) r).trans
      ((hRegistersP r hr).trans ((congrFun (setup_registers radix 2 productAssignments afterScale) r).trans
      ((hRegistersS r (by omega)).trans (cache_high_registers initial r hr))))))
  · unfold clock
    clear * - hClockS hClockP hClockD
    dsimp only [N] at hClockP
    omega

end NLATaylorTranslationExecution
end
