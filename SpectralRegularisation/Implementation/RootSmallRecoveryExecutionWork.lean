module

public import SpectralRegularisation.Implementation.RootSmallRecoveryMetadataWork
public import SpectralRegularisation.Implementation.RootRecoverySplitExecutionWork

@[expose] public section

/-! One fixed ordinary small-query -> factor program. Both query precision
and fresh factor storage are actually computed. The FactorOutput carrier below
is deliberately self-framed, as in ROOT's QueryFacts-at-final pattern; genuine
original-input prefix/high frames and newly established caches are separate.
There is no supplied query state, centre, partition, factor, inverse or trace. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSmallRecovery
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootPrecisionProgram NLARootRecursiveFrames NLABalancedRecoveryStageSequence
  NLARootRecoverySplitExecution NLARootRecoveryEntry
open scoped BigOperators

def recoveryProgram : Program := sequenceProgram (smallProgram 4) NLABalancedRecoveryUniformClock.recoveryProgram
def recoveryClock (m bits : ℕ) : ℝ := (smallClock 4 m bits:ℝ)+1+NLABalancedRecoveryUniformClock.bound m bits
def factorArena (m bits arena : ℕ) : ℕ :=
  NLALargeAnnulusOuterHeadUpper.memoryEnd 4 m (precisionB m bits) arena

theorem factor_at_final {m k bits tag source B : ℕ} {p q : ℂ[X]} {c : ℂ} {s u : MachineState}
    (O : NLABalancedRecoveryFactorOutput.Output m k bits tag source B p q c s u) :
    NLABalancedRecoveryFactorOutput.Output m k bits tag source B p q c u u := by
  refine ⟨?_,O.source_arg,O.tag_arg⟩
  exact {
    count := O.core.count,degree_arg := O.core.degree_arg,factor_degree_arg := O.core.factor_degree_arg
    bits_arg := O.core.bits_arg,original_arg := O.core.original_arg,cached_tag := O.core.cached_tag
    inner_arg := O.core.inner_arg,outer_arg := O.core.outer_arg,inner_count := O.core.inner_count
    outer_count := O.core.outer_count,frontier_arg := O.core.frontier_arg,arena_arg := O.core.arena_arg
    inner_monic := O.core.inner_monic,inner_degree := O.core.inner_degree
    outer_monic := O.core.outer_monic,outer_degree := O.core.outer_degree
    inner_words := O.core.inner_words,outer_words := O.core.outer_words
    inner_roots := O.core.inner_roots,outer_roots := O.core.outer_roots,residual := O.core.residual
    centre := O.core.centre,memory_frame := fun _ _=>rfl,parent_frame := fun _ _=>rfl
    index_frame := fun _ _=>rfl,real_frame := fun _ _=>rfl }

structure Output (m bits source arena k tag : ℕ) (p q : ℂ[X]) (c : ℂ)
    (initial final : MachineState) : Prop where
  factors : NLABalancedRecoveryFactorOutput.Output m k bits tag source (factorArena m bits arena) p q c final final
  inner_end : final.indices 16+2*(k+1) ≤ final.indices 18
  outer_end : final.indices 17+2*(m-k+1) ≤ final.indices 18
  positive_count : 0<k
  count_bound : k ≤ m
  success : tag=1 ∨ tag=2
  circle_proper : tag=1 → k<m
  cluster_factor : tag=2 → q=(X-C c)^k
  parent_cache : ParentCache m bits source arena (initial.indices 5) (initial.indices 33000) final
  precision_cache : final.indices 33309=precisionB m bits
  original_words : ∀ i<m+1,readComplex final.memory source i=p.coeff i
  memory_prefix : ∀ x,x<arena → final.memory x=initial.memory x
  index_frame : ∀ i,40000 ≤ i → final.indices i=initial.indices i
  real_frame : ∀ i,6200 ≤ i → final.registers i=initial.registers i

theorem Output.pc_transfer {m bits source arena k tag : ℕ} {p q : ℂ[X]} {c : ℂ}
    {s u : MachineState} (O : Output m bits source arena k tag p q c s u) (i j : ℕ) :
    Output m bits source arena k tag p q c {s with pc:=i} {u with pc:=j} := by
  exact {
    factors := NLABalancedRecoveryFactorProgram.Output.pc_transfer O.factors j j,inner_end := O.inner_end,outer_end := O.outer_end
    positive_count := O.positive_count,count_bound := O.count_bound,success := O.success
    circle_proper := O.circle_proper,cluster_factor := O.cluster_factor,parent_cache := O.parent_cache
    precision_cache := O.precision_cache,original_words := O.original_words
    memory_prefix := O.memory_prefix,index_frame := O.index_frame,real_frame := O.real_frame }

theorem recoveryProgram_correct (m bits source arena : ℕ) (hm : 2 ≤ m) (hSmall : m ≤ 200)
    (p : ℂ[X]) (hp : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z,p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=0) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hBits : initial.indices 4500=bits)
    (hWords : ∀ i<m+1,readComplex initial.memory source i=p.coeff i) :
    ∃ ticks final k tag q c,execute recoveryProgram ticks initial=some final ∧ Halted recoveryProgram final ∧
      (ticks:ℝ) ≤ recoveryClock m bits ∧ Output m bits source arena k tag p q c initial final := by
  obtain ⟨roots,c,r,k,tag,tq,u,hRun1,hHalt1,hPc1,hClock1,O1,hBudget1⟩:=
    NLARootSmallRecoveryMetadata.smallProgram_correct_with_precision 4 m bits source arena (by decide)
      hm hSmall p hp hDegree hUnit hSeparate initial hpc hM hSource hArena hBits hWords
  obtain ⟨tf,v,q,hRun2,hHalt2,hClock2,O2,hFo,hGo,hkpos,hkm,hCircle,hCluster⟩:=
    recover_from_small_output hm hp hDegree O1
  let final:=relocateState (smallProgram 4).length v
  have hAll : execute recoveryProgram (tq+1+tf) initial=some final :=
    execute_sequence _ _ initial u v tq tf hRun1 hHalt1 hRun2
  have hHalt : Halted recoveryProgram final := halted_sequence _ _ v hHalt2
  have hParent (i : ℕ) (hi : i∈NLABalancedRecoveryFactorOutput.parentIndices) : v.indices i=u.indices i :=
    O2.core.parent_frame i hi
  have hCache : ParentCache m bits source arena (initial.indices 5) (initial.indices 33000) final := by
    rcases O1.cache with ⟨h0,h1,h2,h3,h4,h5,h6⟩
    exact ⟨(hParent _ (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h0,
      (hParent _ (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h1,
      (hParent _ (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h2,
      (hParent _ (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h3,
      (hParent _ (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h4,
      (hParent _ (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h5,
      (hParent _ (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h6⟩
  have hFactorArena : u.indices 32003=factorArena m bits arena := O1.arena_arg
  have hLower : arena ≤ u.indices 32003 := by
    rw [hFactorArena]
    exact NLARootOuterAllocation.query_le_memoryEnd 4 m (precisionB m bits) arena
  have hPhysical : NLABalancedRecoveryFactorOutput.Output m k bits tag source
      (factorArena m bits arena) p q c final final := by
    have O:=factor_at_final O2
    have T:=NLABalancedRecoveryFactorProgram.Output.pc_transfer O ((smallProgram 4).length+v.pc) ((smallProgram 4).length+v.pc)
    simpa only [final,relocateState,←hFactorArena] using T
  have hSuccess : tag=1 ∨ tag=2 := by
    rcases O1.geometry with h|h
    · exact Or.inl h.2.2.1
    · exact Or.inr h.2.2.1
  have hOriginal : ∀ i<m+1,readComplex final.memory source i=p.coeff i := by
    intro i hi
    have hRead : readComplex v.memory source i=readComplex u.memory source i := by
      unfold readComplex
      rw [O2.core.memory_frame _ (Or.inl (by have h:=O1.fresh;omega)),
        O2.core.memory_frame _ (Or.inl (by have h:=O1.fresh;omega))]
    exact hRead.trans (O1.words i hi)
  refine ⟨tq+1+tf,final,k,tag,q,c,hAll,hHalt,?_,?_⟩
  · have hq : (tq:ℝ) ≤ (smallClock 4 m bits:ℝ) := by exact_mod_cast hClock1
    unfold recoveryClock;push_cast;linarith
  · exact {
      factors := hPhysical,inner_end := hFo,outer_end := hGo,positive_count := hkpos,count_bound := hkm
      success := hSuccess,circle_proper := hCircle,cluster_factor := hCluster,parent_cache := hCache
      precision_cache := (hParent 33309 (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans hBudget1
      original_words := hOriginal
      memory_prefix := fun x hx=>(O2.core.memory_frame x (Or.inl (by omega))).trans (O1.memory_frame x (Or.inl hx))
      index_frame := fun i hi=>(O2.core.index_frame i hi).trans (O1.index_frame i hi)
      real_frame := fun i hi=>(O2.core.real_frame i hi).trans (O1.real_frame i hi) }

theorem recoveryProgram_in_caller (before suffix : Program) (stop : Instruction)
    (m bits source arena : ℕ) (hm : 2 ≤ m) (hSmall : m ≤ 200)
    (p : ℂ[X]) (hp : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z,p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=before.length) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hBits : initial.indices 4500=bits)
    (hWords : ∀ i<m+1,readComplex initial.memory source i=p.coeff i) :
    ∃ ticks final k tag q c,execute (embedProgram before recoveryProgram suffix stop) ticks initial=some final ∧
      (embedProgram before recoveryProgram suffix stop)[final.pc]?=some stop ∧
      (ticks:ℝ) ≤ recoveryClock m bits ∧ Output m bits source arena k tag p q c initial final := by
  obtain ⟨t,u,k,tag,q,c,hRun,hHalt,hClock,O⟩:=recoveryProgram_correct m bits source arena hm hSmall p hp hDegree
    hUnit hSeparate {initial with pc:=0} rfl hM hSource hArena hBits hWords
  have h:=embedProgram_execute before recoveryProgram suffix stop t {initial with pc:=0} u hRun
  have hStart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length}=initial
    rw [←hpc]
  rw [hStart] at h
  refine ⟨t,relocateState before.length u,k,tag,q,c,h,embedProgram_halt_target before _ suffix stop u hHalt,hClock,?_⟩
  simpa only [relocateState] using O.pc_transfer initial.pc (before.length+u.pc)

end NLARootSmallRecovery
end
