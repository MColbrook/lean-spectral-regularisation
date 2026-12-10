module

public import SpectralRegularisation.Implementation.RootSmallRecoveryExecutionWork
public import SpectralRegularisation.Implementation.RootRecoverySplitFreshnessWork
public import SpectralRegularisation.Implementation.LargeAnnulusOuterRoundWork
public import SpectralRegularisation.Implementation.AnnulusTargetCountsWork

@[expose] public section

/-! Local actual large-query success -> handoff -> factor endpoint.
Success and ParentCache are the checked posts of the executed derivative/
outer branch. They are not inputs to the eventual whole root solver.
The static code here uses the SAME handoff4 and factor4/2 kernels. Physical
split geometry, source words, both factors, balanced counts, precision and
true memory/register frames are all retained. Imported small13 and earlier
ROOT proofs are attributed reuse with zero repeated credit. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLargeRecoveryHandoff
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootPrecisionProgram NLARootRecursiveFrames NLABalancedRecoveryStageSequence
  NLARootRecoverySplitExecution NLARootRecoveryEntry
  NLARootRadiusEndpoints NLAAnnulusTargetCounts
open scoped BigOperators

def recoveryProgram : Program := sequenceProgram
  (NLARootQueryRecoveryHandoff.handoffProgram 4) NLABalancedRecoveryUniformClock.recoveryProgram

def factorArena (m bits queryArena : ℕ) : ℕ :=
  NLALargeAnnulusOuterHeadUpper.memoryEnd 4 m (precisionB m bits) queryArena

def recoveryClock (m bits : ℕ) : ℝ :=
  (3*Nat.clog 2 (precisionB m bits+9)+35:ℕ)+1+NLABalancedRecoveryUniformClock.bound m bits

structure Output (m bits source parentArena queryArena top phase k tag : ℕ)
    (p q : ℂ[X]) (c : ℂ) (initial final : MachineState) : Prop where
  factors : NLABalancedRecoveryFactorOutput.Output m k bits tag source (factorArena m bits queryArena) p q c final final
  factor_base_lower : factorArena m bits queryArena ≤ final.indices 16
  frontier_lower : factorArena m bits queryArena ≤ final.indices 18
  inner_end : final.indices 16+2*(k+1) ≤ final.indices 18
  outer_end : final.indices 17+2*(m-k+1) ≤ final.indices 18
  positive_count : 0<k
  count_bound : k ≤ m
  success : tag=1 ∨ tag=2
  circle_proper : tag=1 → k<m
  cluster_factor : tag=2 → q=(X-C c)^k
  circle_balance : tag=1 → m ≤ 50*k ∧ m ≤ 50*(m-k) ∧ 50*k ≤ 49*m ∧ 50*(m-k) ≤ 49*m
  cluster_remainder : tag=2 → 50*(m-k)<m
  parent_cache : ParentCache m bits source parentArena top phase final
  precision_cache : final.indices 33309=precisionB m bits
  original_words : ∀ i<m+1,readComplex final.memory source i=p.coeff i
  memory_prefix : ∀ x,x<queryArena → final.memory x=initial.memory x
  index_frame : ∀ i,40000 ≤ i → final.indices i=initial.indices i
  real_frame : ∀ i,6200 ≤ i → final.registers i=initial.registers i

theorem Output.pc_transfer {m bits source parentArena queryArena top phase k tag : ℕ}
    {p q : ℂ[X]} {c : ℂ} {s u : MachineState}
    (O : Output m bits source parentArena queryArena top phase k tag p q c s u) (i j : ℕ) :
    Output m bits source parentArena queryArena top phase k tag p q c {s with pc:=i} {u with pc:=j} := by
  exact {
    factors:=NLABalancedRecoveryFactorProgram.Output.pc_transfer O.factors j j
    factor_base_lower:=O.factor_base_lower,frontier_lower:=O.frontier_lower
    inner_end:=O.inner_end,outer_end:=O.outer_end,positive_count:=O.positive_count,count_bound:=O.count_bound
    success:=O.success,circle_proper:=O.circle_proper,cluster_factor:=O.cluster_factor
    circle_balance:=O.circle_balance,cluster_remainder:=O.cluster_remainder,parent_cache:=O.parent_cache
    precision_cache:=O.precision_cache,original_words:=O.original_words,memory_prefix:=O.memory_prefix
    index_frame:=O.index_frame,real_frame:=O.real_frame }

theorem recoveryProgram_correct_with_runs (m bits source parentArena queryArena n top phase : ℕ)
    (hm : 200<m) (p : ℂ[X]) (hp : p.Monic) (hDegree : p.natDegree=m)
    (hBefore : source+2*(m+1) ≤ queryArena)
    (initial : MachineState) (hpc : initial.pc=0)
    (hMeta : NLALargeAnnulusOuterInitialization.Metadata m (precisionB m bits) source queryArena n initial)
    (hSuccess : NLALargeAnnulusOuterRound.Success 4 m (precisionB m bits) source queryArena p initial)
    (hCache : ParentCache m bits source parentArena top phase initial)
    (hPrecision : initial.indices 33309=precisionB m bits) :
    ∃ ticks final k tag q c,execute recoveryProgram ticks initial=some final ∧ Halted recoveryProgram final ∧
      (ticks:ℝ) ≤ recoveryClock m bits ∧
      Output m bits source parentArena queryArena top phase k tag p q c initial final ∧
      ∃ tq u tf v,execute (NLARootQueryRecoveryHandoff.handoffProgram 4) tq {initial with pc:=0}=some u ∧
        Halted (NLARootQueryRecoveryHandoff.handoffProgram 4) u ∧
        execute NLABalancedRecoveryUniformClock.recoveryProgram tf {u with pc:=0}=some v ∧
        Halted NLABalancedRecoveryUniformClock.recoveryProgram v ∧
        ticks=tq+1+tf ∧ tq=3*Nat.clog 2 (precisionB m bits+9)+35 ∧
        (tf:ℝ) ≤ NLABalancedRecoveryUniformClock.bound m bits ∧
        final=relocateState (NLARootQueryRecoveryHandoff.handoffProgram 4).length v ∧
        Output m bits source parentArena queryArena top phase k tag p q c initial v := by
  obtain ⟨lastInput,roots,c,hc,Q,hNonzero⟩:=hSuccess
  let k:=initial.indices 1
  let tag:=initial.indices 3
  let r:=initial.registers 2
  have hSplit:=successful_split m (precisionB m bits) (targetLower m) (targetUpper m)
    (fun i=>‖roots i-c‖) (max (1+‖c‖) (4*threshold (precisionB m bits))) initial Q.geometric hNonzero
  obtain ⟨u,hRun1,hHalt1,hPc1,hM1,hK1,hBits1,hSource1,hTag1,hArena1,hFront1,
    hLower1,hQueryBefore1,hCentre1,hRadius1,hCache1,hMemory1,hIndex1,hReal1⟩:=
    NLARootQueryRecoveryHandoff.handoffProgram_correct 4 m bits source parentArena queryArena
      (precisionB m bits) top phase k tag c r initial hpc hCache hMeta.1 hMeta.2.2.1
      hMeta.2.2.2.1 rfl rfl Q.centre rfl
  have hOriginal1 : u.indices 33302=source := hCache1.2.2.1
  have hFresh1 : source+2*(m+1) ≤ u.indices 32003 := hBefore.trans hLower1
  have hWords1 : ∀ i<m+1,readComplex u.memory source i=p.coeff i := by
    rw [hMemory1];exact Q.words
  obtain ⟨hLow,hBal,hHigh,hSum⟩:=targets_balanced m (by omega)
  obtain ⟨tf,v,q,hRun2,hHalt2,hClock2,O2,hFo,hGo,hkpos,hkm,hCircle,hCluster,hFactorLower,hFrontLower⟩:=
    NLARootRecoverySplitFreshness.recover_from_split_geometry_fresh m bits k source (u.indices 32003) (targetLower m) (targetUpper m) tag
      (by omega) (by omega) hHigh p hp hDegree roots Q.factor Q.unit c hc r hSplit hFresh1
      {u with pc:=0} rfl hM1 hK1 hBits1 hSource1 rfl hOriginal1 hTag1 hCentre1 hRadius1 hWords1
  let final:=relocateState (NLARootQueryRecoveryHandoff.handoffProgram 4).length v
  let tq:=3*Nat.clog 2 (precisionB m bits+9)+35
  have hAll : execute recoveryProgram (tq+1+tf) initial=some final :=
    execute_sequence _ _ initial u v tq tf hRun1 hHalt1 hRun2
  have hHalt : Halted recoveryProgram final := halted_sequence _ _ v hHalt2
  have parentKeep (i : ℕ) (hi : i∈NLABalancedRecoveryFactorOutput.parentIndices) : v.indices i=u.indices i :=
    O2.core.parent_frame i hi
  have hCacheFinal : ParentCache m bits source parentArena top phase final := by
    rcases hCache1 with ⟨h0,h1,h2,h3,h4,h5,h6⟩
    exact ⟨(parentKeep _ (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h0,
      (parentKeep _ (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h1,
      (parentKeep _ (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h2,
      (parentKeep _ (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h3,
      (parentKeep _ (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h4,
      (parentKeep _ (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h5,
      (parentKeep _ (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h6⟩
  have hPhysical : NLABalancedRecoveryFactorOutput.Output m k bits tag source
      (factorArena m bits queryArena) p q c final final := by
    have O:=NLARootSmallRecovery.factor_at_final O2
    have T:=NLABalancedRecoveryFactorProgram.Output.pc_transfer O
      ((NLARootQueryRecoveryHandoff.handoffProgram 4).length+v.pc)
      ((NLARootQueryRecoveryHandoff.handoffProgram 4).length+v.pc)
    simpa only [final,relocateState,←hArena1,factorArena] using T
  have hTagCases : tag=1 ∨ tag=2 := by
    rcases hSplit with h|h
    · exact Or.inl h.2.2.1
    · exact Or.inr h.2.2.1
  have hBalance : tag=1 → m ≤ 50*k ∧ m ≤ 50*(m-k) ∧ 50*k ≤ 49*m ∧ 50*(m-k) ≤ 49*m := by
    intro ht
    rcases hSplit with h|h
    · exact large_split_bounds m k hm h.1 h.2.1
    · have hz:=h.2.2.1;change tag=2 at hz;omega
  have hRemainder : tag=2 → 50*(m-k)<m := by
    intro ht
    rcases hSplit with h|h
    · have hz:=h.2.2.1;change tag=1 at hz;omega
    · exact large_cluster_remainder m k hm hkm h.1
  have hBudget1 : u.indices 33309=precisionB m bits :=
    (NLARootSmallRecoveryMetadata.handoff_preserves_precision 4 tq initial u hRun1).trans hPrecision
  have hOriginal : ∀ i<m+1,readComplex final.memory source i=p.coeff i := by
    intro i hi
    have hRead : readComplex v.memory source i=readComplex u.memory source i := by
      unfold readComplex
      rw [O2.core.memory_frame _ (Or.inl (by omega)),
        O2.core.memory_frame _ (Or.inl (by omega))]
    exact hRead.trans (hWords1 i hi)
  have hOutput : Output m bits source parentArena queryArena top phase k tag p q c initial final := by
    exact {
      factors:=hPhysical
      factor_base_lower:=by
        change factorArena m bits queryArena ≤ v.indices 16
        simpa only [factorArena,hArena1] using hFactorLower
      frontier_lower:=by
        change factorArena m bits queryArena ≤ v.indices 18
        simpa only [factorArena,hArena1] using hFrontLower
      inner_end:=hFo,outer_end:=hGo,positive_count:=hkpos,count_bound:=hkm
      success:=hTagCases,circle_proper:=hCircle,cluster_factor:=hCluster,circle_balance:=hBalance
      cluster_remainder:=hRemainder,parent_cache:=hCacheFinal
      precision_cache:=(parentKeep 33309 (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans hBudget1
      original_words:=hOriginal
      memory_prefix:=fun x hx=>(O2.core.memory_frame x (Or.inl (by omega))).trans (congrFun hMemory1 x)
      index_frame:=fun i hi=>(O2.core.index_frame i hi).trans (hIndex1 i hi)
      real_frame:=fun i hi=>(O2.core.real_frame i hi).trans (hReal1 i
        (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)) }
  refine ⟨tq+1+tf,final,k,tag,q,c,hAll,hHalt,?_,hOutput,?_⟩
  · unfold recoveryClock
    dsimp [tq]
    push_cast
    linarith
  · have hInitial : {initial with pc:=0}=initial := by rw [←hpc]
    refine ⟨tq,u,tf,v,?_,hHalt1,hRun2,hHalt2,rfl,rfl,hClock2,rfl,?_⟩
    · simpa only [hInitial] using hRun1
    · have h:=hOutput.pc_transfer initial.pc v.pc
      simpa only [final,relocateState] using h

theorem recoveryProgram_correct (m bits source parentArena queryArena n top phase : ℕ)
    (hm : 200<m) (p : ℂ[X]) (hp : p.Monic) (hDegree : p.natDegree=m)
    (hBefore : source+2*(m+1) ≤ queryArena)
    (initial : MachineState) (hpc : initial.pc=0)
    (hMeta : NLALargeAnnulusOuterInitialization.Metadata m (precisionB m bits) source queryArena n initial)
    (hSuccess : NLALargeAnnulusOuterRound.Success 4 m (precisionB m bits) source queryArena p initial)
    (hCache : ParentCache m bits source parentArena top phase initial)
    (hPrecision : initial.indices 33309=precisionB m bits) :
    ∃ ticks final k tag q c,execute recoveryProgram ticks initial=some final ∧ Halted recoveryProgram final ∧
      (ticks:ℝ) ≤ recoveryClock m bits ∧
      Output m bits source parentArena queryArena top phase k tag p q c initial final := by
  obtain ⟨t,u,k,tag,q,c,hRun,hHalt,hClock,O,hParts⟩:=recoveryProgram_correct_with_runs m bits source parentArena queryArena n top phase
    hm p hp hDegree hBefore initial hpc hMeta hSuccess hCache hPrecision
  exact ⟨t,u,k,tag,q,c,hRun,hHalt,hClock,O⟩

end NLARootLargeRecoveryHandoff
end
