module

public import SpectralRegularisation.Implementation.RootSmallRecoveryExecutionWork
public import SpectralRegularisation.Implementation.RootRecoverySplitFreshnessWork
public import SpectralRegularisation.Implementation.RootRecursiveBasePathWork

@[expose] public section

/-! Actual small-query and factor kernels placed inside the SAME fixed root dispatcher, with
both replaced-halt jumps charged. Attribution: the already checked SmallRecovery13
ordinary-input proof is reused; original source
bc593d96497f1be512e67504e5cf40c17033854e61a478bc05762ff3411796b2. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveSmallPath
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootPrecisionProgram NLARootRecursiveFrames NLABalancedRecoveryStageSequence
  NLARootRecoverySplitExecution NLARootRecoveryEntry NLARootSmallRecovery
open scoped BigOperators

theorem small_path_correct (m bits source arena : ℕ) (hm : 2 ≤ m) (hSmall : m ≤ 200)
    (p : ℂ[X]) (hp : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z,p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=NLARootRecursiveCoreProgram.label 4 2 5) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hBits : initial.indices 4500=bits)
    (hWords : ∀ i<m+1,readComplex initial.memory source i=p.coeff i) :
    ∃ ticks final k tag q c,execute NLARootRecursiveCoreProgram.fixedProgram ticks initial=some final ∧
      final.pc=NLARootRecursiveCoreProgram.label 4 2 9 ∧
      (ticks:ℝ) ≤ recoveryClock m bits+1 ∧ Output m bits source arena k tag p q c initial final ∧
      factorArena m bits arena ≤ final.indices 16 ∧ factorArena m bits arena ≤ final.indices 18 := by
  obtain ⟨roots,c,r,k,tag,tq,u,hRun1,hHalt1,hPc1,hClock1,O1,hBudget1⟩:=
    NLARootSmallRecoveryMetadata.smallProgram_correct_with_precision 4 m bits source arena (by decide)
      hm hSmall p hp hDegree hUnit hSeparate {initial with pc:=0} rfl hM hSource hArena hBits hWords
  obtain ⟨tf,v,q,hRun2,hHalt2,hClock2,O2,hFo,hGo,hkpos,hkm,hCircle,hCluster,hFactorLower,hFrontLower⟩:=
    NLARootRecoverySplitFreshness.recover_from_small_output_fresh hm hp hDegree O1
  let queried : MachineState:={u with pc:=NLARootRecursiveCoreProgram.label 4 2 8}
  have hPlace1 : execute NLARootRecursiveCoreProgram.fixedProgram (tq+1) initial=some queried :=
    NLARootRecursiveBasePath.placed_kernel_execute 4 2 5 8 tq (smallProgram 4)
      (by rw [NLARootRecursiveCoreProgram.parts_length];decide) (by rfl)
      initial u hpc hRun1 hHalt1
  let final : MachineState:={v with pc:=NLARootRecursiveCoreProgram.label 4 2 9}
  have hPlace2 : execute NLARootRecursiveCoreProgram.fixedProgram (tf+1) queried=some final :=
    NLARootRecursiveBasePath.placed_kernel_execute 4 2 8 9 tf NLABalancedRecoveryUniformClock.recoveryProgram
      (by rw [NLARootRecursiveCoreProgram.parts_length];decide) (by rfl)
      queried v rfl hRun2 hHalt2
  have hAll : execute NLARootRecursiveCoreProgram.fixedProgram (tq+1+(tf+1)) initial=some final := by
    rw [execute_add,hPlace1,Option.bind_some];exact hPlace2
  have hParent (i : ℕ) (hi : i∈NLABalancedRecoveryFactorOutput.parentIndices) : v.indices i=u.indices i :=
    O2.core.parent_frame i hi
  have hCache : ParentCache m bits source arena (initial.indices 5) (initial.indices 33000) final := by
    rcases O1.cache with ⟨h0,h1,h2,h3,h4,h5,h6⟩
    exact ⟨(hParent 33300 (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h0,
      (hParent 33301 (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h1,
      (hParent 33302 (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h2,
      (hParent 33303 (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h3,
      (hParent 33304 (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h4,
      (hParent 33305 (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h5,
      (hParent 33310 (by simp [NLABalancedRecoveryFactorOutput.parentIndices])).trans h6⟩
  have hFactorArena : u.indices 32003=factorArena m bits arena := O1.arena_arg
  have hLower : arena ≤ u.indices 32003 := by
    rw [hFactorArena]
    exact NLARootOuterAllocation.query_le_memoryEnd 4 m (precisionB m bits) arena
  have hPhysical : NLABalancedRecoveryFactorOutput.Output m k bits tag source
      (factorArena m bits arena) p q c final final := by
    have O:=factor_at_final O2
    have T:=NLABalancedRecoveryFactorProgram.Output.pc_transfer O (NLARootRecursiveCoreProgram.label 4 2 9) (NLARootRecursiveCoreProgram.label 4 2 9)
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
  refine ⟨tq+1+(tf+1),final,k,tag,q,c,hAll,rfl,?_,?_,?_,?_⟩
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


  · simpa only [←hFactorArena] using hFactorLower
  · simpa only [←hFactorArena] using hFrontLower

end NLARootRecursiveSmallPath
end
