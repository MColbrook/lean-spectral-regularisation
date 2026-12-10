module

/- Original coefficient words and a center to all root-distance intervals.
   Taylor operands, products, Graeffe powers, hulls and arrays are computed
   by the one fixed ordinary program. Root lists are ghost interpretation. -/
public import SpectralRegularisation.Implementation.TranslatedRadiiSetupWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace NLATranslatedRadiiExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
open NLATranslatedRadiiProgram NLATranslatedRadiiSetup
open NLARootRadiusEndpointContract NLARootRadiusNumerics NLARootRadiusEndpoints
open scoped BigOperators

theorem translatedRadiiProgram_correct (radix m B source arena : ℕ) (hRadix : 2 ≤ radix) (hm : 2 ≤ m)
    (p : ℂ[X]) (roots : Fin m → ℂ) (c : ℂ) (hFactor : p=∏ i, (X-C (roots i)))
    (hOrder : Monotone (fun i => ‖roots i-c‖)) (hRoots : ∀ i, ‖roots i‖ ≤ 1) (hCenter : ‖c‖ ≤ 16)
    (hSeparate : source+2*(m+1) ≤ arena) (initial : MachineState) (hpc : initial.pc=0)
    (hCount : initial.indices 0=m+1) (hSource : initial.indices 15=source)
    (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hCenterWords : (⟨initial.registers 0,initial.registers 1⟩:ℂ)=c)
    (hWords : ∀ i < m+1, readComplex initial.memory source i=p.coeff i) :
    let out := NLAPolynomialRadiiExecution.outputLayout radix m B arena
    ∃ ticks final, execute (translatedRadiiProgram radix) ticks initial=some final ∧
      Halted (translatedRadiiProgram radix) final ∧ final.pc=address radix 4 ∧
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
      (∀ x, (x < source ∨ source+2*(m+1) ≤ x) →
        (x < arena ∨ workspaceEnd radix m B arena ≤ x) → final.memory x=initial.memory x) ∧
      (∀ r, 4002 ≤ r → final.indices r=initial.indices r) ∧
      (∀ r, 235 ≤ r → final.registers r=initial.registers r) ∧ ticks ≤ clock radix m B := by
  let cached := prepared radix 0 cacheAssignments initial
  have hCacheRun : execute (translatedRadiiProgram radix) 3 initial=some cached :=
    setup_execution radix 0 cacheAssignments (by decide) rfl initial (by simpa [address] using hpc)
  obtain ⟨hCountC,hSourceC,hArenaC,hBC,hZeroC⟩ := cache_values radix (m+1) B source arena initial hCount hSource hArena hB
  have hMemoryC : cached.memory=initial.memory := setup_memory radix 0 cacheAssignments initial
  have hCenterC : (⟨cached.registers 0,cached.registers 1⟩:ℂ)=c := by
    rw [show cached.registers=initial.registers from setup_registers radix 0 cacheAssignments initial]
    exact hCenterWords
  have hDegree : p.natDegree ≤ m := by
    rw [hFactor,NLAGraeffeRootSquaring.product_natDegree]
  obtain ⟨tt,tResult,heT,hhT,hpcT,hCountT,hSourceT,hArenaT,hDegreeT,hCoeffsT,hMemoryT,hIndicesT,hRegistersT,hClockT⟩ :=
    NLATaylorTranslationExecution.translationProgram_correct radix m source arena hRadix p c hDegree hSeparate
      {cached with pc := 0} rfl hCountC hSourceC hArenaC hCenterC
      (by intro i hi;rw [hMemoryC];exact hWords i hi)
  let afterTaylor := returned radix 1 tResult
  have hTaylorRun : execute (translatedRadiiProgram radix) (tt+1) cached=some afterTaylor :=
    execute_call radix 1 (NLATaylorTranslationProgram.translationProgram radix) (by decide) rfl cached tResult rfl tt heT hhT
  let restored := prepared radix 2 restoreAssignments afterTaylor
  have hRestoreRun : execute (translatedRadiiProgram radix) 2 afterTaylor=some restored :=
    setup_execution radix 2 restoreAssignments (by decide) rfl afterTaylor rfl
  obtain ⟨hCountR,hSourceR,hArenaR,hBR⟩ := restore_values radix (m+1) B source arena afterTaylor
    hCountT hSourceT hArenaT ((hIndicesT 4000 (by decide)).trans hBC) ((hIndicesT 4001 (by decide)).trans hZeroC)
  have hMemoryRestore : restored.memory=tResult.memory := setup_memory radix 2 restoreAssignments afterTaylor
  have hFactorT : taylor c p=∏ i, (X-C (roots i-c)) := by
    rw [hFactor]
    exact NLATaylorConvolutionAlgebra.taylor_product_roots roots c
  obtain ⟨tr,rResult,heR,hhR,hpcR,hLeft,hRight,hWork,hZero,hSpec,hMonoL,hMonoU,hCut,hMemoryR,hIndicesR,hRegistersR,hClockR⟩ :=
    NLAPolynomialRadiiOrdered.radiiProgram_ordered_correct radix m B source arena hRadix hm
      (taylor c p) (fun i => roots i-c) hFactorT hOrder
      (NLATaylorConvolutionAlgebra.shifted_roots_cap roots c hRoots hCenter) hSeparate
      {restored with pc := 0} rfl hCountR hSourceR hArenaR hBR
      (by intro i hi;rw [hMemoryRestore];exact hCoeffsT i hi)
  let final := returned radix 3 rResult
  have hRadiiRun : execute (translatedRadiiProgram radix) (tr+1) restored=some final :=
    execute_call radix 3 (NLAPolynomialRadiiProgram.radiiProgram radix) (by decide) rfl restored rResult rfl tr heR hhR
  have hTrace : execute (translatedRadiiProgram radix) (3+((tt+1)+(2+(tr+1)))) initial=some final := by
    rw [execute_add,hCacheRun,Option.bind_some,execute_add,hTaylorRun,Option.bind_some,
      execute_add,hRestoreRun,Option.bind_some,hRadiiRun]
  refine ⟨3+((tt+1)+(2+(tr+1))),final,hTrace,program_halted radix final rfl,rfl,
    hLeft,hRight,hWork,hZero,hSpec,hMonoL,hMonoU,hCut,?_,?_,?_,?_⟩
  · intro x hSourceOut hArenaOut
    have hTaylorOut : x < arena ∨ NLATaylorTranslationSetup.workspaceEnd radix (m+1) arena ≤ x :=
      hArenaOut.imp id (fun h => (taylor_workspace_le radix m B arena).trans h)
    have hRadiiOut : x < arena ∨
        (NLAPolynomialRadiiExecution.outputLayout radix m B arena).workBase+Nat.clog 2 (B+9)+1 ≤ x :=
      hArenaOut.imp id (fun h => (radii_workspace_le radix m B arena).trans h)
    exact (hMemoryR x hSourceOut hRadiiOut).trans ((congrFun hMemoryRestore x).trans
      ((hMemoryT x hSourceOut hTaylorOut).trans (congrFun hMemoryC x)))
  · intro r hr
    exact (hIndicesR r (Nat.le_trans (by decide) hr)).trans
      ((setup_high_frame radix 2 restoreAssignments afterTaylor (Or.inr rfl) r hr).trans
      ((hIndicesT r (Nat.le_trans (by decide) hr)).trans
      (setup_high_frame radix 0 cacheAssignments initial (Or.inl rfl) r hr)))
  · intro r hr
    exact (hRegistersR r hr).trans ((congrFun (setup_registers radix 2 restoreAssignments afterTaylor) r).trans
      ((hRegistersT r (Nat.le_trans (by decide) hr)).trans
      (congrFun (setup_registers radix 0 cacheAssignments initial) r)))
  · unfold clock
    clear * - hClockT hClockR
    omega

end NLATranslatedRadiiExecution
end
