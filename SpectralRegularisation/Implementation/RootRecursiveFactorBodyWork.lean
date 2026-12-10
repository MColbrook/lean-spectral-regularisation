module

public import SpectralRegularisation.Implementation.RootRecursiveContractWork
public import SpectralRegularisation.Implementation.RootRecursiveChainPlacementWork
public import SpectralRegularisation.Implementation.RootFirstChildCopyTraceWork
public import SpectralRegularisation.Implementation.RootFactorNormalizationExecutionWork
public import SpectralRegularisation.Implementation.RootFactorChildrenQualityWork
public import SpectralRegularisation.Implementation.RootFactorReturnMetadataWork
public import SpectralRegularisation.Implementation.RootFirstChildCopyMetadataWork

@[expose] public section

/-! Factor branches of the SAME fixed4/2 recursive instruction list.
The degree-induction premise is a proof property, discharged by the enclosing
strong induction; it is never a machine input. Kernel traces are constructed
from actual words, saved frames and checked local execution contracts.
The enclosing entry floor/query/derivative dispatch remains ROOT-owned. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveFactorBody
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLANaturalIndexCode NLAUniformMatrixScheduler NLARootRecursiveCoreProgram
  NLARootRecursiveCoreControl NLARootRecursiveContract NLARootStableResult
  NLARootRecursiveBasePath NLARootRecursiveChainPlacement NLARootRecursiveReturnRouter
  NLARootRecursiveFrames NLARootFactorReturn NLARootFiniteAssembly
  NLARootCircleNormalizationMath NLARootPrecisionProgram NLAPolynomialCoefficientL1
open scoped BigOperators

theorem child_and_decode
    (m d b source work top parentPhase B k inner outer firstRoots firstFront Fo Go tag frame childSource childArena childPhase : ℕ)
    (hd : d<m) (hPhase : childPhase=2 ∨ childPhase=3)
    (ih : ∀ j,j<m → SolvesDegree j)
    (p : ℂ[X]) (hp : p.Monic) (hDegree : p.natDegree=d)
    (hUnit : ∀ z,p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : childSource+2*(d+1) ≤ childArena)
    (hFrame : frame+18 ≤ childArena) (centreRe centreIm : ℝ)
    (initial : MachineState) (hpc : initial.pc=label 4 2 0)
    (hD : initial.indices 0=d) (hBits : initial.indices 4500=B)
    (hSource : initial.indices 15=childSource) (hArena : initial.indices 17=childArena)
    (hTop : initial.indices 5=frame+18) (hChildPhase : initial.indices 33000=childPhase)
    (hWords : ∀ i<d+1,readComplex initial.memory childSource i=p.coeff i)
    (hSaved : ∀ i<16,initial.memory (frame+i)=
      ((returnWords m b source work top parentPhase B k inner outer firstRoots firstFront Fo Go tag).getD i 0:ℝ))
    (hRe : initial.memory (frame+16)=centreRe) (hIm : initial.memory (frame+17)=centreIm) :
    ∃ tc tr td final, ∃ values : Fin d→ℂ,
      execute fixedProgram (tc+tr+(td+1)) initial=some final ∧
      final.pc=label 4 2 (if childPhase=2 then 13 else 16) ∧ tr≤6 ∧
      td≤returnClock (returnWords m b source work top parentPhase B k inner outer firstRoots firstFront Fo Go tag) ∧
      Rebuilt m b source work top parentPhase B k inner outer firstRoots firstFront Fo Go tag frame d childArena (childArena+2*d) final ∧ final.indices 33201=childArena ∧ final.indices 33202=childArena+2*d ∧
      (∀ i:Fin d,readComplex final.memory childArena i.val=values i) ∧
      coeffNorm ((∏ i,(X-C (values i)))-p) ≤ (1/2:ℝ)^B ∧
      (∀ i<16,final.memory (frame+i)=
        ((returnWords m b source work top parentPhase B k inner outer firstRoots firstFront Fo Go tag).getD i 0:ℝ)) ∧
      final.registers 6000=centreRe ∧ final.registers 6001=centreIm ∧
      (∀ x,x<childArena → final.memory x=initial.memory x) ∧
      (∀ i,40000 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=initial.registers i) := by
  obtain ⟨tc,child,hRunChild,hPcChild,post⟩:=ih d hd B childSource childArena p hp hDegree hUnit hSeparate
    initial hpc hD hBits hSource hArena hWords
  obtain ⟨tr,routed,hRunRouter,hRouterClock,hRouterPc,routedPost,hRouterMem,hRouterReal,hRouterIndex⟩:=
    route_child post hPcChild childPhase (by rcases hPhase with rfl|rfl <;> decide) hChildPhase
  have hSavedR : ∀ i<16,routed.memory (frame+i)=
      ((returnWords m b source work top parentPhase B k inner outer firstRoots firstFront Fo Go tag).getD i 0:ℝ) := by
    intro i hi
    exact (routedPost.memory_prefix _ (by omega)).trans (hSaved i hi)
  have hReR : routed.memory (frame+16)=centreRe :=
    (routedPost.memory_prefix _ (by omega)).trans hRe
  have hImR : routed.memory (frame+17)=centreIm :=
    (routedPost.memory_prefix _ (by omega)).trans hIm
  have hTopR : routed.indices 5=frame+18 := routedPost.stack.trans hTop
  obtain ⟨td,decoded,hRunReturn,hHaltReturn,hPcReturn,hClockReturn,R,hRootsCache,hFrontCache,hCentreRe,hCentreIm,hMemory,hIndex,hReal⟩:=
    NLARootFactorReturnMetadata.returnProgram_correct_with_result_cache m b source work top parentPhase B k inner outer firstRoots firstFront Fo Go tag frame d childArena (childArena+2*d)
      centreRe centreIm {routed with pc:=0} rfl hTopR hSavedR hReR hImR
      routedPost.count routedPost.output_exact routedPost.frontier_exact
  let target : ℕ := if childPhase=2 then 13 else 16
  let final : MachineState:={decoded with pc:=label 4 2 target}
  have hStage : returnStage childPhase<(parts 4 2).length := by
    rcases hPhase with rfl|rfl <;> simp [returnStage,parts_length]
  have hPart : (parts 4 2)[returnStage childPhase]=kernelFragment returnProgram target := by
    rcases hPhase with rfl|rfl <;> rfl
  have hPlaced : execute fixedProgram (td+1) routed=some final :=
    placed_kernel_execute 4 2 (returnStage childPhase) target td returnProgram hStage hPart routed decoded hRouterPc hRunReturn hHaltReturn
  have hBoth : execute fixedProgram (tc+tr+(td+1)) initial=some final := by
    rw [execute_add,execute_add,hRunChild,Option.bind_some,hRunRouter,Option.bind_some]
    exact hPlaced
  obtain ⟨values,hRead,hError⟩:=routedPost.requested.root_words
  have hRead' : ∀ i:Fin d,readComplex routed.memory childArena i.val=values i := by
    have h:= (reads_finRange_iff d childArena routed.memory values).mp (by simpa only [routedPost.output_exact] using hRead)
    intro i
    exact h i.val i.isLt
  have hError' : coeffNorm ((∏ i,(X-C (values i)))-p) ≤ (1/2:ℝ)^B := by
    simpa only [NLARootFactorErrorMerge.coefficientNorm_eq] using hError
  refine ⟨tc,tr,td,final,values,hBoth,rfl,hRouterClock,hClockReturn,R.pc_transfer _,hRootsCache,hFrontCache,?_,hError',?_,hCentreRe,hCentreIm,?_,?_,?_⟩
  · intro i
    change readComplex decoded.memory childArena i.val=values i
    rw [hMemory]
    exact hRead' i
  · intro i hi
    change decoded.memory (frame+i)=_
    exact (congrFun hMemory _).trans (hSavedR i hi)
  · intro x hx
    exact (congrFun hMemory x).trans (routedPost.memory_prefix x hx)
  · intro i hi
    exact (hIndex i hi).trans (routedPost.index_frame i hi)
  · intro i hi
    exact (hReal i hi).trans (routedPost.real_frame i hi)

theorem finish_parent
    (m request k parentArena outerArena top phase tag : ℕ) (hk : k ≤ m)
    (hSeparate : parentArena+2*m ≤ outerArena) (hTags : tag=1 ∨ tag=2)
    (p : ℂ[X]) (innerValues : Fin k→ℂ) (outerValues : Fin (m-k)→ℂ) (centre : ℂ)
    (hQuality : coeffNorm ((∏ i,(X-C (concatValues m k hk innerValues (fun i=>2*outerValues i) i)))-p)<
      (1/2:ℝ)^(effectiveRequest m request))
    (origin initial : MachineState) (hpc : initial.pc=label 4 2 16)
    (hM : initial.indices 33300=m) (hWork : initial.indices 33303=parentArena+2*m)
    (hK : initial.indices 32009=k) (hTag : initial.indices 32011=tag)
    (hRoots : initial.indices 19=outerArena) (hTop : initial.indices 33304=top)
    (hPhase : initial.indices 33305=phase) (hOriginTop : origin.indices 5=top)
    (hOriginPhase : origin.indices 33000=phase)
    (hInner : tag=1 → ∀ i:Fin k,readComplex initial.memory parentArena i.val=innerValues i)
    (hCluster : tag=2 → ∀ i:Fin k,innerValues i=centre)
    (hCentre : (⟨initial.registers 6000,initial.registers 6001⟩:ℂ)=centre)
    (hOuter : ∀ i:Fin (m-k),readComplex initial.memory outerArena i.val=outerValues i)
    (hPrefix : ∀ x,x<parentArena → initial.memory x=origin.memory x)
    (hHigh : ∀ i,40000 ≤ i → initial.indices i=origin.indices i)
    (hReal : ∀ i,6200 ≤ i → initial.registers i=origin.registers i) :
    ∃ tm final,execute fixedProgram (tm+8) initial=some final ∧ tm≤23*m+88 ∧
      final.pc=label 4 2 20 ∧ RootCallPost m request parentArena p origin final := by
  let r1:=run NLARootStableOutput.outputAssignments {initial with pc:=0}
  obtain ⟨hRun1,hHalt1⟩:=NLARootStableOutput.output_execute {initial with pc:=0} rfl
  obtain ⟨hOut1,hM1,hWork1,hMem1,hReal1⟩:=NLARootStableOutput.output_values m parentArena {initial with pc:=0} hM hWork
  let ready : MachineState:={r1 with pc:=label 4 2 17}
  have hPlace1 : execute fixedProgram 5 initial=some ready :=
    placed_kernel_execute 4 2 16 17 4 NLARootStableOutput.outputProgram
      (by rw [parts_length];decide) (by rfl) initial r1 hpc hRun1 hHalt1
  let guarded:=branched ready 32011 2 (label 4 2 18) (label 4 2 19)
  have hGuard : execute fixedProgram 2 ready=some guarded := merge_tag_guard 4 2 ready rfl
  have hIdx1 (i : ℕ) (hi : i∉[33514,33529,20]) : r1.indices i=initial.indices i := by
    apply run_index_outside
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    simp [NLARootStableOutput.outputAssignments,destination]
    omega
  have hIdxG (i : ℕ) (hi : i∉[33514,33529,20,33524]) : guarded.indices i=initial.indices i := by
    have hi24 : i≠33524 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
      exact hi.2.2.2
    have hi1 : i∉[33514,33529,20] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi ⊢
      exact ⟨hi.1,hi.2.1,hi.2.2.1⟩
    exact ((branched_frames ready 32011 2 _ _).2.2 i hi24).trans (hIdx1 i hi1)
  have hReadyTag : ready.indices 32011=tag := (hIdx1 32011 (by decide)).trans hTag
  have hGM : guarded.indices 33300=m := (hIdxG _ (by decide)).trans hM
  have hGK : guarded.indices 32009=k := (hIdxG _ (by decide)).trans hK
  have hGT : guarded.indices 32011=tag := (hIdxG _ (by decide)).trans hTag
  have hGR : guarded.indices 19=outerArena := (hIdxG _ (by decide)).trans hRoots
  have hGTop : guarded.indices 33304=top := (hIdxG _ (by decide)).trans hTop
  have hGPhase : guarded.indices 33305=phase := (hIdxG _ (by decide)).trans hPhase
  have hGOut : guarded.indices 20=parentArena := by
    exact ((branched_frames ready 32011 2 _ _).2.2 20 (by decide)).trans hOut1
  have hGMem : guarded.memory=initial.memory := hMem1
  have hGReal : guarded.registers=initial.registers := hReal1
  have hGC : (⟨guarded.registers 6000,guarded.registers 6001⟩:ℂ)=centre := by rw [hGReal];exact hCentre
  have merge : ∃ tm out,
      execute fixedProgram (tm+1) guarded=some out ∧ tm≤23*m+88 ∧ out.pc=label 4 2 20 ∧
      out.indices 18=m ∧ out.indices 19=parentArena ∧ out.indices 20=parentArena+2*m ∧
      out.indices 5=top ∧ out.indices 33000=phase ∧
      (∀ i:Fin k,readComplex out.memory parentArena i.val=innerValues i) ∧
      (∀ i:Fin (m-k),readComplex out.memory (parentArena+2*k) i.val=2*outerValues i) ∧
      (∀ x,x<parentArena ∨ parentArena+2*m ≤ x → out.memory x=initial.memory x) ∧
      (∀ i,40000 ≤ i → out.indices i=initial.indices i) ∧
      (∀ i,6200 ≤ i → out.registers i=initial.registers i) := by
    rcases hTags with ht|ht
    · have hPcG : guarded.pc=label 4 2 18 := by simp [guarded,branched,hReadyTag,ht]
      obtain ⟨tm,v,hRun,hHalt,hClock,hCount,hOut,hFront,hStack,hP,hIn,hO,hMem,hI,hR⟩:=
        NLARootFactorMerge.stableCircleMergeProgram_correct m k outerArena parentArena top phase hk
          (Or.inr hSeparate) {guarded with pc:=0} rfl hGM hGK hGR hGOut hGTop hGPhase
      let out : MachineState:={v with pc:=label 4 2 20}
      have hPlaced : execute fixedProgram (tm+1) guarded=some out :=
        placed_kernel_execute 4 2 18 20 tm NLARootFactorMerge.stableCircleMergeProgram
          (by rw [parts_length];decide) (by rfl) guarded v hPcG hRun hHalt
      refine ⟨tm,out,hPlaced,hClock,rfl,hCount,hOut,hFront,hStack,hP,?_,?_,?_,?_,?_⟩
      · intro i;exact (hIn i.val i.isLt).trans (by rw [hGMem];exact hInner ht i)
      · intro i;rw [hO i.val i.isLt,hGMem,hOuter i]
      · intro x hx;exact (hMem x hx).trans (congrFun hGMem x)
      · intro i hi;exact (hI i hi).trans (hIdxG i (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];omega))
      · intro i hi;exact (hR i hi).trans (congrFun hGReal i)
    · have hPcG : guarded.pc=label 4 2 19 := by simp [guarded,branched,hReadyTag,ht]
      obtain ⟨tm,v,hRun,hHalt,hClock,hCount,hOut,hFront,hStack,hP,hIn,hO,hMem,hI,hR⟩:=
        NLARootFactorMerge.stableClusterMergeProgram_correct m k outerArena parentArena top phase hk
          (Or.inr hSeparate) centre {guarded with pc:=0} rfl hGM hGK hGR hGOut hGTop hGPhase hGC
      let out : MachineState:={v with pc:=label 4 2 20}
      have hPlaced : execute fixedProgram (tm+1) guarded=some out :=
        placed_kernel_execute 4 2 19 20 tm NLARootFactorMerge.stableClusterMergeProgram
          (by rw [parts_length];decide) (by rfl) guarded v hPcG hRun hHalt
      refine ⟨tm,out,hPlaced,hClock,rfl,hCount,hOut,hFront,hStack,hP,?_,?_,?_,?_,?_⟩
      · intro i;exact (hIn i.val i.isLt).trans (hCluster ht i).symm
      · intro i;rw [hO i.val i.isLt,hGMem,hOuter i]
      · intro x hx;exact (hMem x hx).trans (congrFun hGMem x)
      · intro i hi;exact (hI i hi).trans (hIdxG i (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];omega))
      · intro i hi;exact (hR i hi).trans (congrFun hGReal i)
  obtain ⟨tm,out,hRunM,hClockM,hPcM,hCount,hOut,hFront,hStack,hPhaseOut,hInnerOut,hOuterOut,hMemOut,hIOut,hROut⟩:=merge
  have hAll : execute fixedProgram (tm+8) initial=some out := by
    rw [show tm+8=5+(2+(tm+1)) by omega,execute_add,hPlace1,Option.bind_some,execute_add,hGuard,Option.bind_some]
    exact hRunM
  refine ⟨tm,out,hAll,hClockM,hPcM,?_⟩
  refine ⟨?_,hOut,hFront,hPhaseOut.trans hOriginPhase.symm⟩
  refine ⟨hCount,by rw [hOut],by rw [hOut,hFront],?_,hStack.trans hOriginTop.symm,?_,?_,?_⟩
  · refine ⟨concatValues m k hk innerValues (fun i=>2*outerValues i),?_,?_⟩
    · rw [hOut]
      exact concat_reads m k parentArena hk innerValues (fun i=>2*outerValues i) out.memory
        (fun j hj=>hInnerOut ⟨j,hj⟩) (fun j hj=>hOuterOut ⟨j,hj⟩)
    · rw [NLARootFactorErrorMerge.coefficientNorm_eq]
      exact le_of_lt hQuality
  · intro x hx;exact (hMemOut x (Or.inl hx)).trans (hPrefix x hx)
  · intro i hi;exact (hIOut i hi).trans (hHigh i hi)
  · intro i hi;exact (hROut i hi).trans (hReal i hi)

theorem outer_child_and_finish
    (m request k source parentArena work top phase Fo Go tag frame factorBase innerSource outerSource childArena firstRoots firstFront : ℕ)
    (hm : 2 ≤ m) (hkpos : 0<k) (hk : k ≤ m) (hTags : tag=1 ∨ tag=2)
    (ih : ∀ d,d<m → SolvesDegree d)
    (hWork : work=parentArena+2*m) (hFrame : work ≤ frame) (hChild : frame+18 ≤ childArena)
    (p F : ℂ[X]) (centre : ℂ) (factorState : MachineState)
    (O : NLABalancedRecoveryFactorOutput.Output m k (effectiveRequest m request) tag source factorBase p F centre factorState factorState)
    (a : Fin k→ℂ)
    (hA : tag=1 → coeffNorm ((∏ i,(X-C (a i)))-normalizedCircle k 0 2 F) ≤
      (1/2:ℝ)^(precisionB m (effectiveRequest m request)))
    (hCluster : tag=2 → F=(X-C centre)^k)
    (origin initial : MachineState) (hpc : initial.pc=label 4 2 14)
    (hCache : ParentCache m (effectiveRequest m request) source work top phase initial)
    (hB : initial.indices 33309=precisionB m (effectiveRequest m request))
    (hK : initial.indices 32009=k) (hOuter : initial.indices 33512=outerSource)
    (hArena : initial.indices 33513=childArena) (hBase : initial.indices 33510=frame)
    (hOuterMonic : (normalizedCircle (m-k) 0 2 (p /ₘ F)).Monic)
    (hOuterDegree : (normalizedCircle (m-k) 0 2 (p /ₘ F)).natDegree=m-k)
    (hOuterUnit : ∀ z,(normalizedCircle (m-k) 0 2 (p /ₘ F)).IsRoot z → ‖z‖ ≤ 1)
    (hOuterEnd : outerSource+2*(m-k+1) ≤ childArena)
    (hOuterWords : ∀ i<m-k+1,readComplex initial.memory outerSource i=(normalizedCircle (m-k) 0 2 (p /ₘ F)).coeff i)
    (hSaved : ∀ i<16,initial.memory (frame+i)=
      ((returnWords m (effectiveRequest m request) source work top phase (precisionB m (effectiveRequest m request))
        k innerSource outerSource firstRoots firstFront Fo Go tag).getD i 0:ℝ))
    (hRe : initial.memory (frame+16)=centre.re) (hIm : initial.memory (frame+17)=centre.im)
    (hInner : tag=1 → ∀ i:Fin k,readComplex initial.memory parentArena i.val=2*a i)
    (hOriginTop : origin.indices 5=top) (hOriginPhase : origin.indices 33000=phase)
    (hPrefix : ∀ x,x<parentArena → initial.memory x=origin.memory x)
    (hHigh : ∀ i,40000 ≤ i → initial.indices i=origin.indices i)
    (hReal : ∀ i,6200 ≤ i → initial.registers i=origin.registers i) :
    ∃ tc tr td tm final,
      execute fixedProgram ((9+(tc+tr+(td+1)))+(tm+8)) initial=some final ∧
      tr≤6 ∧ td≤returnClock (returnWords m (effectiveRequest m request) source work top phase
        (precisionB m (effectiveRequest m request)) k innerSource outerSource firstRoots firstFront Fo Go tag) ∧
      tm≤23*m+88 ∧ final.pc=label 4 2 20 ∧ RootCallPost m request parentArena p origin final := by
  let args:=run NLARootFactorChildSetup.outerCallAssignments {initial with pc:=0}
  obtain ⟨hRunArgs,hHaltArgs⟩:=NLARootFactorChildSetup.assignments_execute
    NLARootFactorChildSetup.outerCallAssignments {initial with pc:=0} rfl
  obtain ⟨hD,hS,hAr,hBits,hTop,hPhase⟩:=NLARootFactorChildSetup.outer_values m k outerSource childArena
    (precisionB m (effectiveRequest m request)) frame {initial with pc:=0} hCache.1 hK hOuter hArena hB hBase
  have hMemArgs : args.memory=initial.memory := run_memory _ _
  have hRealArgs : args.registers=initial.registers := run_reals _ _
  have hIndexArgs (i : ℕ) (hi : 40000 ≤ i) : args.indices i=initial.indices i :=
    NLARootFactorChildSetup.high_frame _ (Or.inr (Or.inl rfl)) _ i hi
  let ready : MachineState:={args with pc:=label 4 2 0}
  have hPlaceArgs : execute fixedProgram 9 initial=some ready :=
    placed_kernel_execute 4 2 14 0 8 NLARootFactorChildSetup.outerCallProgram
      (by rw [parts_length];decide) (by rfl) initial args hpc hRunArgs hHaltArgs
  obtain ⟨tc,tr,td,decoded,b,hRunChild,hPcChild,hClockRouter,hClockReturn,R,hRootCache,hFrontCache,hRootWords,hRootError,
      hSavedD,hReD,hImD,hPrefixD,hIndexD,hRealD⟩:=
    child_and_decode m (m-k) (effectiveRequest m request) source work top phase
      (precisionB m (effectiveRequest m request)) k innerSource outerSource firstRoots firstFront Fo Go tag frame
      outerSource childArena 3 (by omega) (Or.inr rfl) ih
      (normalizedCircle (m-k) 0 2 (p /ₘ F)) hOuterMonic hOuterDegree hOuterUnit hOuterEnd hChild
      centre.re centre.im ready rfl hD hBits hS hAr hTop hPhase
      (by simpa only [ready,hMemArgs] using hOuterWords)
      (by simpa only [ready,hMemArgs] using hSaved)
      (by simpa only [ready,hMemArgs] using hRe) (by simpa only [ready,hMemArgs] using hIm)
  let innerValues : Fin k→ℂ := if tag=1 then (fun i=>2*a i) else fun _=>centre
  have hQuality : coeffNorm ((∏ i,(X-C (concatValues m k hk innerValues (fun i=>2*b i) i)))-p)<
      (1/2:ℝ)^(effectiveRequest m request) := by
    rcases hTags with ht|ht
    · have Ot : NLABalancedRecoveryFactorOutput.Output m k (effectiveRequest m request) 1 source factorBase p F centre factorState factorState := by simpa only [ht] using O
      simpa only [innerValues,ht,ite_true] using
        NLARootFactorChildrenQuality.circle_children_quality hk Ot a b (hA ht) hRootError
    · have Ot : NLABalancedRecoveryFactorOutput.Output m k (effectiveRequest m request) 2 source factorBase p F centre factorState factorState := by simpa only [ht] using O
      simpa only [innerValues,ht,show ¬(2:ℕ)=1 from by decide,if_false] using
        NLARootFactorChildrenQuality.cluster_child_quality hk Ot (hCluster ht) b hRootError
  have hInnerD : tag=1 → ∀ i:Fin k,readComplex decoded.memory parentArena i.val=innerValues i := by
    intro ht i
    have hKeep : readComplex decoded.memory parentArena i.val=readComplex initial.memory parentArena i.val := by
      unfold readComplex
      rw [hPrefixD _ (by omega),hPrefixD _ (by omega),hMemArgs]
    simpa only [innerValues,ht,ite_true] using hKeep.trans (hInner ht i)
  have hCentreD : (⟨decoded.registers 6000,decoded.registers 6001⟩:ℂ)=centre := by
    exact Complex.ext hReD hImD
  have hHighD (i : ℕ) (hi : 40000 ≤ i) : decoded.indices i=origin.indices i :=
    (hIndexD i hi).trans ((hIndexArgs i hi).trans (hHigh i hi))
  have hRealsD (i : ℕ) (hi : 6200 ≤ i) : decoded.registers i=origin.registers i :=
    (hRealD i hi).trans ((congrFun hRealArgs i).trans (hReal i hi))
  have hPrefD (x : ℕ) (hx : x<parentArena) : decoded.memory x=origin.memory x :=
    (hPrefixD x (by omega)).trans ((congrFun hMemArgs x).trans (hPrefix x hx))
  obtain ⟨tm,final,hRunFinish,hClockMerge,hPcFinal,post⟩:=finish_parent m request k parentArena childArena top phase tag hk
    (by omega) hTags p innerValues b centre hQuality origin decoded (by simpa using hPcChild)
    R.parent_cache.1 (R.parent_cache.2.2.2.1.trans hWork) R.factor_count R.split_tag R.child_roots
    R.parent_cache.2.2.2.2.1 R.parent_cache.2.2.2.2.2.1 hOriginTop hOriginPhase hInnerD
    (by intro ht i;simp [innerValues,ht]) hCentreD hRootWords hPrefD hHighD hRealsD
  refine ⟨tc,tr,td,tm,final,?_,hClockRouter,hClockReturn,hClockMerge,hPcFinal,post⟩
  rw [execute_add,execute_add,hPlaceArgs,Option.bind_some,hRunChild,Option.bind_some]
  exact hRunFinish

theorem normalized_factor_body
    (m request k source parentArena work top phase Fo Go tag frame factorBase : ℕ)
    (hm : 2 ≤ m) (hkpos : 0<k) (hk : k ≤ m) (hTags : tag=1 ∨ tag=2)
    (hCircle : tag=1 → k<m) (ih : ∀ d,d<m → SolvesDegree d)
    (hWork : work=parentArena+2*m) (hFrame : work ≤ frame)
    (p F : ℂ[X]) (centre : ℂ) (factorState origin initial : MachineState)
    (O : NLABalancedRecoveryFactorOutput.Output m k (effectiveRequest m request) tag source factorBase p F centre factorState factorState)
    (hCluster : tag=2 → F=(X-C centre)^k)
    (N : NLARootFactorNormalization.Output 4 m (effectiveRequest m request) source work top phase
      (precisionB m (effectiveRequest m request)) k Fo Go tag frame F (p /ₘ F) factorState initial)
    (hpc : initial.pc=label 4 2 10)
    (hOriginTop : origin.indices 5=top) (hOriginPhase : origin.indices 33000=phase)
    (hPrefix : ∀ x,x<parentArena → initial.memory x=origin.memory x)
    (hHigh : ∀ i,40000 ≤ i → initial.indices i=origin.indices i)
    (hReal : ∀ i,6200 ≤ i → initial.registers i=origin.registers i) :
    ∃ ticks final,execute fixedProgram ticks initial=some final ∧ final.pc=label 4 2 20 ∧
      RootCallPost m request parentArena p origin final := by
  let S:=NLARootFactorNormalization.innerSource frame
  let T:=NLARootFactorNormalization.outerSource 4 k frame
  let A:=NLARootFactorNormalization.childArena 4 m k frame
  have hSA : S+2*(k+1) ≤ A := N.inner_end
  have hTA : T+2*(m-k+1) ≤ A := N.outer_end
  have hS : frame+18 ≤ S := le_refl _
  have hT : frame+18 ≤ T := by
    dsimp [T,NLARootFactorNormalization.outerSource,NLARootFactorNormalization.innerSource,
      NLARootCirclePreparationProgram.workspaceEnd];omega
  have hA : frame+18 ≤ A := by dsimp [S,NLARootFactorNormalization.innerSource] at hSA;omega
  have hCRe : initial.memory (frame+16)=centre.re :=
    N.saved_centre_re.trans (congrArg Complex.re O.core.centre)
  have hCIm : initial.memory (frame+17)=centre.im :=
    N.saved_centre_im.trans (congrArg Complex.im O.core.centre)
  let guarded:=branched initial 32011 2 (label 4 2 11) (label 4 2 14)
  have hGuard : execute fixedProgram 2 initial=some guarded := child_tag_guard 4 2 initial hpc
  have hGM : guarded.memory=initial.memory := rfl
  have hGR : guarded.registers=initial.registers := rfl
  have hGI (i : ℕ) (hi : i≠33524) : guarded.indices i=initial.indices i :=
    (branched_frames initial 32011 2 _ _).2.2 i hi
  have hGC : ParentCache m (effectiveRequest m request) source work top phase guarded := by
    rcases N.parent_cache with ⟨h0,h1,h2,h3,h4,h5,h6⟩
    exact ⟨(hGI _ (by decide)).trans h0,(hGI _ (by decide)).trans h1,(hGI _ (by decide)).trans h2,
      (hGI _ (by decide)).trans h3,(hGI _ (by decide)).trans h4,(hGI _ (by decide)).trans h5,(hGI _ (by decide)).trans h6⟩
  have hGHigh (i : ℕ) (hi : 40000 ≤ i) : guarded.indices i=origin.indices i :=
    (hGI i (by omega)).trans (hHigh i hi)
  have hGReal (i : ℕ) (hi : 6200 ≤ i) : guarded.registers i=origin.registers i := hReal i hi
  have hGPref (x : ℕ) (hx : x<parentArena) : guarded.memory x=origin.memory x := hPrefix x hx
  rcases hTags with ht|ht
  · have hkproper : k<m := hCircle ht
    have hGpc : guarded.pc=label 4 2 11 := by simp [guarded,branched,N.tag_cache,ht]
    let args:=run NLARootFactorChildSetup.innerCallAssignments {guarded with pc:=0}
    obtain ⟨hRunArgs,hHaltArgs⟩:=NLARootFactorChildSetup.assignments_execute
      NLARootFactorChildSetup.innerCallAssignments {guarded with pc:=0} rfl
    obtain ⟨hD,hSrc,hAr,hBits,hTop,hPhase⟩:=NLARootFactorChildSetup.inner_values k S A
      (precisionB m (effectiveRequest m request)) frame {guarded with pc:=0}
      ((hGI _ (by decide)).trans N.count_cache) ((hGI _ (by decide)).trans N.inner_pointer)
      ((hGI _ (by decide)).trans N.arena_pointer) ((hGI _ (by decide)).trans N.precision_cache)
      ((hGI _ (by decide)).trans N.frame_pointer)
    have hArgsMem : args.memory=initial.memory := run_memory _ _
    have hArgsReal : args.registers=initial.registers := run_reals _ _
    have hArgsHigh (i : ℕ) (hi : 40000 ≤ i) : args.indices i=origin.indices i :=
      (NLARootFactorChildSetup.high_frame _ (Or.inl rfl) _ i hi).trans (hGHigh i hi)
    let ready : MachineState:={args with pc:=label 4 2 0}
    have hPlaceArgs : execute fixedProgram 9 guarded=some ready :=
      placed_kernel_execute 4 2 11 0 8 NLARootFactorChildSetup.innerCallProgram
        (by rw [parts_length];decide) (by rfl) guarded args hGpc hRunArgs hHaltArgs
    obtain ⟨tc,tr,td,decoded,a,hRunChild,hPcChild,hClockRouter,hClockReturn,R,hRootCache,hFrontCache,
        hRootWords,hRootError,hSavedD,hReD,hImD,hPrefixD,hIndexD,hRealD⟩:=
      child_and_decode m k (effectiveRequest m request) source work top phase
        (precisionB m (effectiveRequest m request)) k S T 0 0 Fo Go tag frame S A 2 hkproper (Or.inl rfl) ih
        (normalizedCircle k 0 2 F) N.inner_monic N.inner_degree N.inner_unit hSA hA centre.re centre.im
        ready rfl hD hBits hSrc hAr hTop hPhase
        (by simpa only [ready,hArgsMem] using N.inner_words)
        (by simpa only [ready,hArgsMem] using N.saved_words)
        (by simpa only [ready,hArgsMem] using hCRe) (by simpa only [ready,hArgsMem] using hCIm)
    obtain ⟨tcopy,copied,hTraceCopy,hClockCopy,hFirstRoots,hRestart,hRestartArg,hFrameArg,hCopiedWords,
        hSavedCopy,hMemCopy,hHighCopy,hRealCopy⟩:=
      NLARootFirstChildCopyTrace.copySources_trace m (effectiveRequest m request) source work top phase
        (precisionB m (effectiveRequest m request)) k S T Fo Go tag frame parentArena A hk hWork
        (by omega) hA a {decoded with pc:=0} rfl R.parent_cache.1 R.parent_cache.2.2.2.1
        R.factor_count hRootCache R.frame_base hRootWords hSavedD
    have hTraceCopy' : ChainExecution firstCopySources decoded tcopy copied :=
      NLARootFirstChildCopyMetadata.chain_initial_pc _ (by simp [firstCopySources]) decoded copied tcopy 0 hTraceCopy
    have hMetadata:=NLARootFirstChildCopyMetadata.trace_metadata decoded copied tcopy hTraceCopy'
    let afterCopy : MachineState:={copied with pc:=label 4 2 14}
    have hPlaceCopy : execute fixedProgram tcopy decoded=some afterCopy :=
      placed_chain_execute 4 2 13 14 tcopy firstCopySources (by simp [firstCopySources])
        (by rw [parts_length];decide) (by rfl) decoded copied (by simpa using hPcChild) hTraceCopy'
    have hCC : ParentCache m (effectiveRequest m request) source work top phase afterCopy := by
      rcases R.parent_cache with ⟨h0,h1,h2,h3,h4,h5,h6⟩
      exact ⟨(hMetadata 33300 (by simp [NLARootFirstChildCopyMetadata.protectedIndices])).trans h0,
        (hMetadata 33301 (by simp [NLARootFirstChildCopyMetadata.protectedIndices])).trans h1,
        (hMetadata 33302 (by simp [NLARootFirstChildCopyMetadata.protectedIndices])).trans h2,
        (hMetadata 33303 (by simp [NLARootFirstChildCopyMetadata.protectedIndices])).trans h3,
        (hMetadata 33304 (by simp [NLARootFirstChildCopyMetadata.protectedIndices])).trans h4,
        (hMetadata 33305 (by simp [NLARootFirstChildCopyMetadata.protectedIndices])).trans h5,
        (hMetadata 33310 (by simp [NLARootFirstChildCopyMetadata.protectedIndices])).trans h6⟩
    have hParentEnd : parentArena+2*k ≤ frame := by
      calc
        parentArena+2*k ≤ parentArena+2*m := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hk) _
        _ = work := hWork.symm
        _ ≤ frame := hFrame
    have hReadyMemory : ready.memory=initial.memory := hArgsMem
    have hCopyUpper (x : ℕ) (hx : frame+18 ≤ x) : copied.memory x=decoded.memory x :=
      hMemCopy x (Or.inr (hParentEnd.trans ((Nat.le_add_right frame 18).trans hx)))
        (ne_of_gt ((Nat.add_lt_add_left (by decide : 10<18) frame).trans_le hx))
        (ne_of_gt ((Nat.add_lt_add_left (by decide : 11<18) frame).trans_le hx))
    have hOuterAtD : ∀ i<m-k+1,readComplex decoded.memory T i=(normalizedCircle (m-k) 0 2 (p /ₘ F)).coeff i := by
      intro i hi
      have hRead:=NLARootFactorNormalization.read_before decoded.memory ready.memory A T (m-k+1) i hPrefixD hTA hi
      exact hRead.trans (by simpa only [ready,hArgsMem] using N.outer_words i hi)
    have hOuterAtC : ∀ i<m-k+1,readComplex afterCopy.memory T i=(normalizedCircle (m-k) 0 2 (p /ₘ F)).coeff i := by
      intro i hi
      have hRead:=NLARootFactorNormalization.read_after copied.memory decoded.memory (frame+18) T i hCopyUpper hT
      exact hRead.trans (hOuterAtD i hi)
    have hReC : afterCopy.memory (frame+16)=centre.re := by
      change copied.memory (frame+16)=centre.re
      calc
        copied.memory (frame+16) = decoded.memory (frame+16) :=
          hMemCopy (frame+16) (Or.inr (hParentEnd.trans (Nat.le_add_right frame 16)))
            (ne_of_gt (Nat.add_lt_add_left (by decide : 10<16) frame))
            (ne_of_gt (Nat.add_lt_add_left (by decide : 11<16) frame))
        _ = ready.memory (frame+16) :=
          hPrefixD (frame+16) ((Nat.add_lt_add_left (by decide : 16<18) frame).trans_le hA)
        _ = initial.memory (frame+16) := congrFun hReadyMemory _
        _ = centre.re := hCRe
    have hImC : afterCopy.memory (frame+17)=centre.im := by
      change copied.memory (frame+17)=centre.im
      calc
        copied.memory (frame+17) = decoded.memory (frame+17) :=
          hMemCopy (frame+17) (Or.inr (hParentEnd.trans (Nat.le_add_right frame 17)))
            (ne_of_gt (Nat.add_lt_add_left (by decide : 10<17) frame))
            (ne_of_gt (Nat.add_lt_add_left (by decide : 11<17) frame))
        _ = ready.memory (frame+17) :=
          hPrefixD (frame+17) ((Nat.add_lt_add_left (by decide : 17<18) frame).trans_le hA)
        _ = initial.memory (frame+17) := congrFun hReadyMemory _
        _ = centre.im := hCIm
    have hPrefixC (x : ℕ) (hx : x<parentArena) : afterCopy.memory x=origin.memory x :=
      (hMemCopy x (Or.inl hx) (by omega) (by omega)).trans
        ((hPrefixD x (by omega)).trans ((congrFun hArgsMem x).trans (hPrefix x hx)))
    have hHighC (i : ℕ) (hi : 40000 ≤ i) : afterCopy.indices i=origin.indices i :=
      (hHighCopy i hi).trans ((hIndexD i hi).trans (hArgsHigh i hi))
    have hRealC (i : ℕ) (hi : 6200 ≤ i) : afterCopy.registers i=origin.registers i :=
      (hRealCopy i hi).trans ((hRealD i hi).trans ((congrFun hArgsReal i).trans (hReal i hi)))
    obtain ⟨tc2,tr2,td2,tm,final,hRunTail,hRClock,hDClock,hMClock,hPcFinal,post⟩:=
      outer_child_and_finish m request k source parentArena work top phase Fo Go tag frame factorBase S T A parentArena A
        hm hkpos hk (Or.inl ht) ih hWork hFrame hA p F centre factorState O a
        (fun _=>hRootError) hCluster origin afterCopy rfl hCC
        ((hMetadata 33309 (by simp [NLARootFirstChildCopyMetadata.protectedIndices])).trans R.precision_cache)
        ((hMetadata 32009 (by simp [NLARootFirstChildCopyMetadata.protectedIndices])).trans R.factor_count)
        ((hMetadata 33512 (by simp [NLARootFirstChildCopyMetadata.protectedIndices])).trans R.outer_normal)
        hRestartArg hFrameArg N.outer_monic N.outer_degree N.outer_unit hTA hOuterAtC hSavedCopy hReC hImC
        (fun _=>hCopiedWords) hOriginTop hOriginPhase hPrefixC hHighC hRealC
    refine ⟨2+(9+(tc+tr+(td+1)))+tcopy+((9+(tc2+tr2+(td2+1)))+(tm+8)),final,?_,hPcFinal,post⟩
    rw [execute_add,execute_add,execute_add,hGuard,Option.bind_some,execute_add,hPlaceArgs,Option.bind_some,
      hRunChild,Option.bind_some,hPlaceCopy,Option.bind_some]
    exact hRunTail
  · have hGpc : guarded.pc=label 4 2 14 := by simp [guarded,branched,N.tag_cache,ht]
    let a : Fin k→ℂ := fun _=>0
    obtain ⟨tc,tr,td,tm,final,hRunTail,hRClock,hDClock,hMClock,hPcFinal,post⟩:=
      outer_child_and_finish m request k source parentArena work top phase Fo Go tag frame factorBase S T A 0 0
        hm hkpos hk (Or.inr ht) ih hWork hFrame hA p F centre factorState O a
        (by intro h;omega) hCluster origin guarded hGpc hGC
        ((hGI _ (by decide)).trans N.precision_cache) ((hGI _ (by decide)).trans N.count_cache)
        ((hGI _ (by decide)).trans N.outer_pointer) ((hGI _ (by decide)).trans N.arena_pointer)
        ((hGI _ (by decide)).trans N.frame_pointer) N.outer_monic N.outer_degree N.outer_unit hTA
        N.outer_words N.saved_words hCRe hCIm (by intro h;omega)
        hOriginTop hOriginPhase hGPref hGHigh hGReal
    refine ⟨2+((9+(tc+tr+(td+1)))+(tm+8)),final,?_,hPcFinal,post⟩
    rw [execute_add,hGuard,Option.bind_some]
    exact hRunTail

theorem factor_body
    (m request k source parentArena work top phase tag factorBase : ℕ)
    (hm : 2 ≤ m) (hkpos : 0<k) (hk : k ≤ m) (hTags : tag=1 ∨ tag=2)
    (hCircle : tag=1 → k<m) (ih : ∀ d,d<m → SolvesDegree d)
    (hWork : work=parentArena+2*m)
    (p F : ℂ[X]) (centre : ℂ) (origin initial : MachineState)
    (hpc : initial.pc=label 4 2 9)
    (O : NLABalancedRecoveryFactorOutput.Output m k (effectiveRequest m request) tag source factorBase p F centre initial initial)
    (hCluster : tag=2 → F=(X-C centre)^k)
    (hInnerEnd : initial.indices 16+2*(k+1) ≤ initial.indices 18)
    (hOuterEnd : initial.indices 17+2*(m-k+1) ≤ initial.indices 18)
    (hFrame : work ≤ initial.indices 18)
    (hCache : ParentCache m (effectiveRequest m request) source work top phase initial)
    (hB : initial.indices 33309=precisionB m (effectiveRequest m request))
    (hOriginTop : origin.indices 5=top) (hOriginPhase : origin.indices 33000=phase)
    (hPrefix : ∀ x,x<parentArena → initial.memory x=origin.memory x)
    (hHigh : ∀ i,40000 ≤ i → initial.indices i=origin.indices i)
    (hReal : ∀ i,6200 ≤ i → initial.registers i=origin.registers i) :
    ∃ ticks final,execute fixedProgram ticks initial=some final ∧ final.pc=label 4 2 20 ∧
      RootCallPost m request parentArena p origin final := by
  let Fo:=initial.indices 16
  let Go:=initial.indices 17
  let frame:=initial.indices 18
  obtain ⟨tn,normalized,hRunN,hHaltN,hPcN,hClockN,N⟩:=
    NLARootFactorNormalization.normalizationProgram_correct 4 m (effectiveRequest m request) source work top phase
      (precisionB m (effectiveRequest m request)) k Fo Go tag frame (by decide) hk F (p /ₘ F)
      O.core.inner_monic O.core.inner_degree O.core.outer_monic O.core.outer_degree
      (fun z hz=>le_of_lt (O.core.inner_roots z hz)) (fun z hz=>le_of_lt (O.core.outer_roots z hz))
      hInnerEnd hOuterEnd {initial with pc:=0} rfl hCache hB O.core.factor_degree_arg O.core.inner_arg
      O.core.outer_arg O.tag_arg O.core.frontier_arg O.core.inner_words O.core.outer_words
  let ready : MachineState:={normalized with pc:=label 4 2 10}
  have hPlaceN : execute fixedProgram (tn+1) initial=some ready :=
    placed_kernel_execute 4 2 9 10 tn (NLARootFactorNormalization.normalizationProgram 4)
      (by rw [parts_length];decide) (by rfl) initial normalized hpc hRunN hHaltN
  have N' : NLARootFactorNormalization.Output 4 m (effectiveRequest m request) source work top phase
      (precisionB m (effectiveRequest m request)) k Fo Go tag frame F (p /ₘ F) initial ready := by
    have h:=N.pc_transfer initial.pc (label 4 2 10)
    simpa only [ready] using h
  have hPrefixN (x : ℕ) (hx : x<parentArena) : ready.memory x=origin.memory x :=
    (N.memory_prefix x (by dsimp [frame];omega)).trans (hPrefix x hx)
  have hHighN (i : ℕ) (hi : 40000 ≤ i) : ready.indices i=origin.indices i :=
    (N.high_indices i hi).trans (hHigh i hi)
  have hRealN (i : ℕ) (hi : 6200 ≤ i) : ready.registers i=origin.registers i :=
    (N.real_frame i hi).trans (hReal i hi)
  obtain ⟨tb,final,hRunB,hPcB,post⟩:=normalized_factor_body m request k source parentArena work top phase Fo Go tag frame factorBase
    hm hkpos hk hTags hCircle ih hWork hFrame p F centre initial origin ready O hCluster N' rfl
    hOriginTop hOriginPhase hPrefixN hHighN hRealN
  refine ⟨tn+1+tb,final,?_,hPcB,post⟩
  rw [execute_add,hPlaceN,Option.bind_some]
  exact hRunB

end NLARootRecursiveFactorBody
end
