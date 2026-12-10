module

public import SpectralRegularisation.Implementation.FastL1SweepDataWork

@[expose] public section

/-! Derivation of the sweep's initial history from its actual charged setup, ordinary stored
sorted X records, and the constructed empty tree. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1TreeParentLoopData NLAFastL1TreeMeaning NLAFastL1GeneratedPointMath
  NLAFastL1SweepCandidates NLAFastL1SweepOutputMath NLAFastL1SweepPrefixMath
  NLAFastL1SweepProgram NLAFastL1SweepData

theorem setup_outer (n xBase outBase treeBase D source : ℕ) (original : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ) (baseline : ℕ → ℝ) (s : MachineState)
    (hInputs : Inputs n xBase outBase treeBase D s) (hRead : ReadsRows s.memory xBase xs)
    (hBound : Boundaries (2^D) ys treeBase 0 s.memory)
    (hEmpty : Full D n treeBase yLabels (score original source sx sy) ∅ s.memory)
    (hInitial : ∀ q,q<n → s.memory (outBase+q)=baseline q) :
    Outer n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline 0 0 (setupState s) := by
  have hMemory : (setupState s).memory=s.memory:=by simp [setupState,run_memory]
  have hTree : Full D n treeBase yLabels (score original source sx sy) (inserted xLabels 0) (setupState s).memory:=by
    rw [hMemory,inserted_zero]
    exact hEmpty
  have hOutputs : Processed n 0 outBase xLabels (score original source sx sy) baseline
      (candidates n source original sx sy) (setupState s).memory:=by
    rw [hMemory]
    exact processed_zero n outBase xLabels _ baseline _ s.memory hInitial
  have hShared : Shared n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline 0 0 (setupState s):=by
    refine {
      params:=setup_params n xBase outBase treeBase D s hInputs
      query_position:=?_
      insert_position:=?_
      query_pointer:=?_
      insert_pointer:=?_
      query_bound:=by omega
      insert_bound:=by omega
      read_x:=by rw [hMemory];exact hRead
      boundaries:=by rw [hMemory];exact hBound
      tree:=hTree
      outputs:=hOutputs}
    all_goals simp [setupState,setupAssignments,run,applyAssignment,destination,value,hInputs.x_base]
  exact ⟨hShared,fun _ j hj=>False.elim (by omega)⟩

end NLAFastL1SweepSetup
end
