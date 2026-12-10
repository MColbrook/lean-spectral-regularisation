module

public import SpectralRegularisation.Implementation.FastL1TreePrefixLoopWork

@[expose] public section

/-! Complete fixed-code prefix minimum, including initialization of its
empty accumulator. Only stored tree invariants produced by previous
code are consumed; no supplied path, clock or query answer is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreePrefixRoot
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1Record NLAFastL1KeyLabelOrder
  NLAFastL1TreeShape NLAFastL1TreeParentLoopData NLAFastL1TreeMeaning NLAFastL1TreePrefixProgram
  NLAFastL1TreePrefixMetadata NLAFastL1TreePrefixMath NLAFastL1MinimumAccumulatorCorrect
  NLAFastL1TreePrefixLoop

theorem prefixProgram_correct (D treeBase q : ℕ) (qKey : ℝ) (xs : List Record)
    (labels : ℕ → ℕ) (f : ℕ → ℝ) (active : Finset ℕ) (s : MachineState) (hp : s.pc=0)
    (hBase : s.indices 114600=treeBase) (hLimit : s.indices 114601=2^D-1)
    (hLabel : s.registers 7=(q:ℝ)) (hKey : s.registers 14=qKey) (hOrder : xs.Pairwise Earlier)
    (hBound : Boundaries (2^D) xs treeBase 0 s.memory)
    (hFull : Full D xs.length treeBase labels f active s.memory) :
    ∃ ticks final,execute prefixProgram ticks s=some final ∧ Halted prefixProgram final ∧
      MinimumAt final 12 13 f (activePrefix xs 0 D labels active q qKey) ∧
      final.memory=s.memory ∧
      (∀ i,i<114410 ∨ (114411 ≤ i ∧ i<114421) ∨ (114429 ≤ i ∧ i<114602) ∨ 114615 ≤ i →
        final.indices i=s.indices i) ∧
      (∀ i,18 ≤ i → final.registers i=s.registers i) ∧
      final.registers 7=s.registers 7 ∧ final.registers 14=s.registers 14 ∧ ticks ≤ 41*D+43 := by
  let ready:=setupState s
  have hMemory : ready.memory=s.memory:=by simp [ready,setupState,run_memory]
  have hP : Params D treeBase q qKey ready := {
    base:=by simp [ready,setupState,setupAssignments,run,applyAssignment,destination,value,hBase]
    limit:=by simp [ready,setupState,setupAssignments,run,applyAssignment,destination,value,hLimit]
    zero:=by simp [ready,setupState,setupAssignments,run,applyAssignment,destination,value]
    one:=by simp [ready,setupState,setupAssignments,run,applyAssignment,destination,value]
    two:=by simp [ready,setupState,setupAssignments,run,applyAssignment,destination,value]
    nine:=by simp [ready,setupState,setupAssignments,run,applyAssignment,destination,value]
    point_label:=by simpa [ready,setupState,run_reals] using hLabel
    point_key:=by simpa [ready,setupState,run_reals] using hKey}
  have hIndex : ready.indices 114602=nodeIndex 0 0:=by
    simp [ready,setupState,setupAssignments,run,applyAssignment,destination,value,nodeIndex]
  have hOld : MinimumAt ready 12 13 f ∅:=Or.inl ⟨by simp [ready,setupState],rfl⟩
  have hBoundReady : Boundaries (2^D) xs treeBase 0 ready.memory:=by rw [hMemory];exact hBound
  have hFullReady : Full D xs.length treeBase labels f active ready.memory:=by rw [hMemory];exact hFull
  obtain ⟨t,final,hRest,hHalt,hMin,hMem,ht⟩:=prefix_suffix_correct D D treeBase q 0 0 qKey xs labels f active ∅ ready
    (by omega) rfl hP hIndex (by simp) hOrder hBoundReady hFullReady hOld
  have hAll : execute prefixProgram (6+t) s=some final:=by
    rw [execute_add,setup_execute s hp,Option.bind_some]
    exact hRest
  obtain ⟨hI,hR,hSeven,hFourteen⟩:=NLAFastL1TreePrefixAudit.execution_frames s final (6+t) hAll
  exact ⟨6+t,final,hAll,hHalt,by simpa only [Finset.empty_union] using hMin,
    hMem.trans hMemory,hI,hR,hSeven,hFourteen,by omega⟩

end NLAFastL1TreePrefixRoot
end
