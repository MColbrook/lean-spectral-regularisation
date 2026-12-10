module

public import SpectralRegularisation.Implementation.RootRecursiveEntryWork
public import SpectralRegularisation.Implementation.RootRecursiveBoundedSmallPathWork
public import SpectralRegularisation.Implementation.RootRecursiveBoundedLargePathWork
public import SpectralRegularisation.Implementation.RootRecursiveCertifiedFactorBodyWork
public import SpectralRegularisation.Implementation.RootRecursionConcreteAllocationWork

@[expose] public section

/-! Timed strong-degree composition for the SAME fixed4/2 root program.
Only explicit finite local-cost formulas remain as proof premises; ROOT's
separate local budget module discharges these before the final endpoint.
No future trace/tree correctness is supplied. All child profiles are derived
from the actual bounded factor allocations and the concrete invocation cap.
Attribution: old qualitative composition and checked execution leaves reused
with zero repeated credit. No earlier source, program or object is changed.
-/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveTimedComposition
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootRecursiveCertifiedContract NLARootRecursiveCoreProgram NLARootRecursiveBasePath
  NLARootRecursiveEntry NLARootRecursiveCertifiedFactorBody NLARootStableResult
  NLARootPrecisionProgram NLARootRecursionGlobalProfile NLARootRecursionConcreteAllocation
  NLARootRecursionAddressEnvelope NLARootSplitNumerics NLARootRecursionTreeBound
  NLARootRecursionPositiveMass NLAAnnulusTargetCounts

def SmallBudget (n rootBits initialArena : ℕ) (D : ℝ) : Prop :=
  ∀ m request source arena top phase k tag Fo Go frame : ℕ,
    2≤m → m≤200 →
    profile n rootBits initialArena (growth n rootBits) m request source arena top phase →
    source≤arena → 0<k → k≤m → (tag=1 ∨ tag=2) →
    Fo≤frame → Go≤frame → arena+2*m≤frame →
    frame≤NLARootSmallRecovery.factorArena m (effectiveRequest m request) (arena+2*m)+4000000*(m+1)^3 →
    (15:ℝ)+(NLARootSmallRecovery.recoveryClock m (effectiveRequest m request)+1)+
      (factorOverhead m request k source arena (arena+2*m) top phase Fo Go tag frame:ℝ)≤D

def LargeBudget (n rootBits initialArena : ℕ) (D : ℝ) : Prop :=
  ∀ m request source arena top phase k tag Fo Go frame queryArena : ℕ,
    200<m →
    profile n rootBits initialArena (growth n rootBits) m request source arena top phase →
    source≤arena → 0<k → k≤m → (tag=1 ∨ tag=2) →
    Fo≤frame → Go≤frame → arena+2*m≤frame →
    queryArena≤arena+32*(m+1)^2 →
    frame≤NLARootLargeRecoveryHandoff.factorArena m (effectiveRequest m request) queryArena+4000000*(m+1)^3 →
    (15:ℝ)+NLARootRecursiveCertifiedLargePath.largeOverheadBound m (effectiveRequest m request)
      source (arena+2*m) top phase+
      (factorOverhead m request k source arena (arena+2*m) top phase Fo Go tag frame:ℝ)≤D*weight m

theorem small_tree (D : ℝ) (m k tag overhead inner outer : ℕ)
    (hm : 2≤m) (hSmall : m≤200) (hkpos : 0<k) (hk : k≤m)
    (hTags : tag=1 ∨ tag=2) (hCircle : tag=1 → k<m)
    (hClock : (overhead:ℝ)≤D) (hOuter : TraceTree D (m-k) outer)
    (hInner : tag=1 → TraceTree D k inner) (hZero : tag=2 → inner=0) :
    TraceTree D m (overhead+inner+outer) := by
  rcases hTags with ht|ht
  · exact TraceTree.smallCircle m k overhead inner outer hm hSmall hkpos (hCircle ht) hClock (hInner ht) hOuter
  · rw [hZero ht,Nat.add_zero]
    exact TraceTree.smallCluster m k overhead outer hm hSmall hkpos hk hClock hOuter

theorem large_tree (D : ℝ) (m k tag overhead derivative inner outer : ℕ)
    (hm : 200<m) (hk : k≤m) (hTags : tag=1 ∨ tag=2)
    (hBalance : tag=1 → m≤50*k ∧ m≤50*(m-k) ∧ 50*k≤49*m ∧ 50*(m-k)≤49*m)
    (hRemainder : tag=2 → 50*(m-k)<m)
    (hClock : (overhead:ℝ)≤D*weight m)
    (hDerivative : TraceTree D (derivativeDegree m) derivative)
    (hOuter : TraceTree D (m-k) outer) (hInner : tag=1 → TraceTree D k inner)
    (hZero : tag=2 → inner=0) : TraceTree D m (overhead+derivative+inner+outer) := by
  obtain ⟨hG,hH⟩:=large_targets m hm
  rcases hTags with ht|ht
  · have hB:=hBalance ht
    have hg : targetLower m≤k := by rw [hG];unfold lowerCount;omega
    have hh : k≤targetUpper m := by rw [hH];unfold upperCount lowerCount;omega
    exact TraceTree.largeCircle m k overhead derivative inner outer hm hg hh hClock hDerivative (hInner ht) hOuter
  · have hR:=hRemainder ht
    have hh : targetUpper m<k := by rw [hH];unfold upperCount lowerCount;omega
    rw [hZero ht,Nat.add_zero]
    exact TraceTree.largeCluster m k overhead derivative outer hm hk hh hClock hDerivative hOuter

theorem solves_degree (n rootBits initialArena : ℕ) (D : ℝ) (hBaseCost : (26:ℝ)≤D)
    (hSmallCost : SmallBudget n rootBits initialArena D)
    (hLargeCost : LargeBudget n rootBits initialArena D) (m : ℕ) :
    CertifiedSolvesDegree (profile n rootBits initialArena (growth n rootBits)) D m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro request source arena p hp hDegree hUnit hSeparate initial hpc hM hBits hSource hArena hWords hProfile
    by_cases hBase : m≤1
    · obtain ⟨t,final,hRun,hPc,hClock,post⟩:=
        base_path_correct 4 2 m request source arena hBase p hp hDegree initial hpc hM hBits hSource hArena hWords
      have ht : (t:ℝ)≤26 := by exact_mod_cast hClock
      exact ⟨t,final,hRun,hPc,post,TraceTree.base m t hBase (ht.trans hBaseCost)⟩
    have hm : 2≤m := by omega
    let work:=arena+2*m
    have hWork : work=arena+2*m := rfl
    have hBefore : source+2*(m+1)≤work := hSeparate.trans (by dsimp [work];omega)
    have hSourceBefore : source≤arena := by omega
    obtain ⟨te,entered,hEntry,hEntryClock,hEntryPc,hEntryM,hEntryB,hEntryA,
      hEntryS,hEntryTop,hEntryPhase,hEntryMem,hEntryReal,hEntryHigh⟩:=
        nonbase_entry m request arena hm initial hpc hM hBits hArena
    have hEnteredSource : entered.indices 15=source := hEntryS.trans hSource
    have hEnteredArena : entered.indices 17=work := hEntryA
    have hEnteredWords : ∀ j<m+1,readComplex entered.memory source j=p.coeff j := by
      rw [hEntryMem];exact hWords
    have hEntryRealClock : (te:ℝ)≤15 := by exact_mod_cast hEntryClock
    by_cases hSmall : m≤200
    · have hSmallPc : entered.pc=label 4 2 5 := by simpa only [if_pos hSmall] using hEntryPc
      obtain ⟨tq,factored,k,tag,F,c,hQuery,hFactoredPc,hQueryClock,O,hFactorLower,hFrontLower,hFrontUpper⟩:=
        NLARootRecursiveBoundedSmallPath.small_path_bounded m (effectiveRequest m request) source work hm hSmall
          p hp hDegree hUnit hBefore entered hSmallPc hEntryM hEnteredSource hEnteredArena hEntryB hEnteredWords
      have hFactorBefore : work≤NLARootSmallRecovery.factorArena m (effectiveRequest m request) work :=
        NLARootOuterAllocation.query_le_memoryEnd 4 m (precisionB m (effectiveRequest m request)) work
      have hFrame : work≤factored.indices 18 := hFactorBefore.trans hFrontLower
      have hCache : NLARootRecursiveFrames.ParentCache m (effectiveRequest m request) source work
          (initial.indices 5) (initial.indices 33000) factored := by
        simpa only [hEntryTop,hEntryPhase] using O.parent_cache
      have hPrefix : ∀ x,x<arena → factored.memory x=initial.memory x := by
        intro x hx;exact (O.memory_prefix x (by dsimp [work];omega)).trans (congrFun hEntryMem x)
      have hHigh : ∀ i,40000 ≤ i → factored.indices i=initial.indices i :=
        fun i hi=>(O.index_frame i hi).trans (hEntryHigh i hi)
      have hReal : ∀ i,6200 ≤ i → factored.registers i=initial.registers i :=
        fun i hi=>(O.real_frame i hi).trans (congrFun hEntryReal i)
      have hInnerProfile : tag=1 → profile n rootBits initialArena (growth n rootBits) k
          (precisionB m (effectiveRequest m request)) (NLARootFactorNormalization.innerSource (factored.indices 18))
          (NLARootFactorNormalization.childArena 4 m k (factored.indices 18)) (factored.indices 18+18) 2 := by
        intro ht
        exact small_factor_child_profile n rootBits initialArena m request source arena (initial.indices 5)
          (initial.indices 33000) k (factored.indices 18) k (NLARootFactorNormalization.innerSource (factored.indices 18)) 2
          hProfile O.count_bound (O.circle_proper ht) (by intro h;omega) hFrontUpper (by decide)
      have hOuterProfile : profile n rootBits initialArena (growth n rootBits) (m-k)
          (precisionB m (effectiveRequest m request)) (NLARootFactorNormalization.outerSource 4 k (factored.indices 18))
          (NLARootFactorNormalization.childArena 4 m k (factored.indices 18)) (factored.indices 18+18) 3 := by
        exact small_factor_child_profile n rootBits initialArena m request source arena (initial.indices 5)
          (initial.indices 33000) k (factored.indices 18) (m-k) (NLARootFactorNormalization.outerSource 4 k (factored.indices 18)) 3
          hProfile O.count_bound (by have h:=O.positive_count;omega) (by intro h;omega) hFrontUpper (by decide)
      obtain ⟨tb,ob,ti,tOuter,final,hBody,hFinalPc,post,hOuterTree,hInnerTree,hZero,hBodyTime,hOverhead⟩:=
        factor_body (profile n rootBits initialArena (growth n rootBits)) D m request k source arena work
          (initial.indices 5) (initial.indices 33000) tag (NLARootSmallRecovery.factorArena m (effectiveRequest m request) work)
          hm O.positive_count O.count_bound O.success O.circle_proper ih hWork p F c initial factored
          hFactoredPc O.factors O.cluster_factor O.inner_end O.outer_end hFrame hInnerProfile hOuterProfile
          hCache O.precision_cache rfl rfl hPrefix hHigh hReal
      have hFo : factored.indices 16≤factored.indices 18 := by have h:=O.inner_end;omega
      have hGo : factored.indices 17≤factored.indices 18 := by have h:=O.outer_end;omega
      have hCost:=hSmallCost m request source arena (initial.indices 5) (initial.indices 33000)
        k tag (factored.indices 16) (factored.indices 17) (factored.indices 18) hm hSmall hProfile hSourceBefore
        O.positive_count O.count_bound O.success hFo hGo hFrame hFrontUpper
      have hOverheadR : (ob:ℝ)≤(factorOverhead m request k source arena work (initial.indices 5)
          (initial.indices 33000) (factored.indices 16) (factored.indices 17) tag (factored.indices 18):ℝ) := by
        exact_mod_cast hOverhead
      have hClock : ((te+tq+ob:ℕ):ℝ)≤D := by
        push_cast
        linarith only [hEntryRealClock,hQueryClock,hOverheadR,hCost]
      have tree:=small_tree D m k tag (te+tq+ob) ti tOuter hm hSmall O.positive_count O.count_bound
        O.success O.circle_proper hClock hOuterTree hInnerTree hZero
      have hAll : execute fixedProgram (te+(tq+tb)) initial=some final := by
        have hTail : execute fixedProgram (tq+tb) entered=some final := by
          rw [execute_add,hQuery,Option.bind_some];exact hBody
        rw [execute_add,hEntry,Option.bind_some];exact hTail
      refine ⟨te+(tq+tb),final,hAll,hFinalPc,post,?_⟩
      have hTime : te+(tq+tb)=(te+tq+ob)+ti+tOuter := by omega
      rw [hTime];exact tree
    · have hLarge : 200<m := by omega
      have hLargePc : entered.pc=label 4 2 6 := by simpa only [if_neg hSmall] using hEntryPc
      have hDerivativeProfile := derivative_profile n rootBits initialArena m request source arena
        (initial.indices 5) (initial.indices 33000) hProfile hLarge
      have hDerivativeProfile' : profile n rootBits initialArena (growth n rootBits) (derivativeDegree m)
          (childExponent m (derivativeDegree m) (dilation m) (effectiveRequest m request))
          (NLAHighDerivativeSetup.outputBase m work) (NLAHighDerivativeSetup.workspaceEnd m work+18)
          (NLAHighDerivativeSetup.workspaceEnd m work+18) 1 := by
        simpa only [derivativeArena,work] using hDerivativeProfile
      obtain ⟨tq,oq,td,factored,k,tag,F,c,queryArena,outer,hQuery,hFactoredPc,hQueryTime,hDerivativeTree,
        hQueryClock,hQueryFormula,O,hFrontUpper,hWorkQuery,hQueryPrefix,hQueryHigh,hQueryReal⟩:=
          NLARootRecursiveBoundedLargePath.large_path_bounded (profile n rootBits initialArena (growth n rootBits)) D
            m (effectiveRequest m request) source work hLarge ih p hp hDegree hUnit hBefore entered hLargePc
            hEntryM hEntryB hEnteredSource hEnteredArena hEnteredWords hDerivativeProfile'
      have hQueryUpper : queryArena≤arena+32*(m+1)^2 := by
        rw [hQueryFormula]
        simpa only [derivativeArena,work] using derivative_query_upper m (derivativeDegree m) arena (Nat.sub_le _ _)
      have hFactorBefore : work≤NLARootLargeRecoveryHandoff.factorArena m (effectiveRequest m request) queryArena :=
        hWorkQuery.trans (NLARootOuterAllocation.query_le_memoryEnd 4 m (precisionB m (effectiveRequest m request)) queryArena)
      have hFrame : work≤factored.indices 18 := hFactorBefore.trans O.frontier_lower
      have hCache : NLARootRecursiveFrames.ParentCache m (effectiveRequest m request) source work
          (initial.indices 5) (initial.indices 33000) factored := by
        simpa only [hEntryTop,hEntryPhase] using O.parent_cache
      have hPrefix : ∀ x,x<arena → factored.memory x=initial.memory x := by
        intro x hx;exact (hQueryPrefix x (by dsimp [work];omega)).trans (congrFun hEntryMem x)
      have hHigh : ∀ i,40000 ≤ i → factored.indices i=initial.indices i :=
        fun i hi=>(hQueryHigh i hi).trans (hEntryHigh i hi)
      have hReal : ∀ i,6200 ≤ i → factored.registers i=initial.registers i :=
        fun i hi=>(hQueryReal i hi).trans (congrFun hEntryReal i)
      have hInnerProfile : tag=1 → profile n rootBits initialArena (growth n rootBits) k
          (precisionB m (effectiveRequest m request)) (NLARootFactorNormalization.innerSource (factored.indices 18))
          (NLARootFactorNormalization.childArena 4 m k (factored.indices 18)) (factored.indices 18+18) 2 := by
        intro ht
        exact large_factor_child_profile n rootBits initialArena m request source arena (initial.indices 5)
          (initial.indices 33000) k (factored.indices 18) queryArena k (NLARootFactorNormalization.innerSource (factored.indices 18)) 2
          hProfile O.count_bound (O.circle_proper ht) (fun _=>(O.circle_balance ht).2.2.1) hQueryUpper hFrontUpper (by decide)
      have hOuterProfile : profile n rootBits initialArena (growth n rootBits) (m-k)
          (precisionB m (effectiveRequest m request)) (NLARootFactorNormalization.outerSource 4 k (factored.indices 18))
          (NLARootFactorNormalization.childArena 4 m k (factored.indices 18)) (factored.indices 18+18) 3 := by
        apply large_factor_child_profile n rootBits initialArena m request source arena (initial.indices 5)
          (initial.indices 33000) k (factored.indices 18) queryArena (m-k) (NLARootFactorNormalization.outerSource 4 k (factored.indices 18)) 3
          hProfile O.count_bound (by have h:=O.positive_count;omega) ?_ hQueryUpper hFrontUpper (by decide)
        intro _
        rcases O.success with ht|ht
        · exact (O.circle_balance ht).2.2.2
        · have h:=O.cluster_remainder ht;omega
      obtain ⟨tb,ob,ti,tOuter,final,hBody,hFinalPc,post,hOuterTree,hInnerTree,hZero,hBodyTime,hOverhead⟩:=
        factor_body (profile n rootBits initialArena (growth n rootBits)) D m request k source arena work
          (initial.indices 5) (initial.indices 33000) tag (NLARootLargeRecoveryHandoff.factorArena m (effectiveRequest m request) queryArena)
          hm O.positive_count O.count_bound O.success O.circle_proper ih hWork p F c initial factored
          hFactoredPc O.factors O.cluster_factor O.inner_end O.outer_end hFrame hInnerProfile hOuterProfile
          hCache O.precision_cache rfl rfl hPrefix hHigh hReal
      have hFo : factored.indices 16≤factored.indices 18 := by have h:=O.inner_end;omega
      have hGo : factored.indices 17≤factored.indices 18 := by have h:=O.outer_end;omega
      have hCost:=hLargeCost m request source arena (initial.indices 5) (initial.indices 33000)
        k tag (factored.indices 16) (factored.indices 17) (factored.indices 18) queryArena hLarge hProfile hSourceBefore
        O.positive_count O.count_bound O.success hFo hGo hFrame hQueryUpper hFrontUpper
      have hOverheadR : (ob:ℝ)≤(factorOverhead m request k source arena work (initial.indices 5)
          (initial.indices 33000) (factored.indices 16) (factored.indices 17) tag (factored.indices 18):ℝ) := by
        exact_mod_cast hOverhead
      have hQueryClock' : (oq:ℝ)≤NLARootRecursiveCertifiedLargePath.largeOverheadBound m (effectiveRequest m request)
          source work (initial.indices 5) (initial.indices 33000) := by
        simpa only [hEntryTop,hEntryPhase] using hQueryClock
      have hClock : ((te+oq+ob:ℕ):ℝ)≤D*weight m := by
        push_cast
        linarith only [hEntryRealClock,hQueryClock',hOverheadR,hCost]
      have tree:=large_tree D m k tag (te+oq+ob) td ti tOuter hLarge O.count_bound O.success O.circle_balance
        O.cluster_remainder hClock hDerivativeTree hOuterTree hInnerTree hZero
      have hAll : execute fixedProgram (te+(tq+tb)) initial=some final := by
        have hTail : execute fixedProgram (tq+tb) entered=some final := by
          rw [execute_add,hQuery,Option.bind_some];exact hBody
        rw [execute_add,hEntry,Option.bind_some];exact hTail
      refine ⟨te+(tq+tb),final,hAll,hFinalPc,post,?_⟩
      have hTime : te+(tq+tb)=(te+oq+ob)+td+ti+tOuter := by omega
      rw [hTime];exact tree

end NLARootRecursiveTimedComposition
end
