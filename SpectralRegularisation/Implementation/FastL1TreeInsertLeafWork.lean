module

public import SpectralRegularisation.Implementation.FastL1TreeInsertUpdateWork

@[expose] public section

/-! Actual terminal descent iteration: the leaf itself is updated before
the executed leaf guard stops. The complete new active set is then
represented at every level of the constructed tree. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeInsertLeaf
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TreeShape NLAFastL1TreeMeaning
  NLAFastL1TreeInsertProgram NLAFastL1TreeInsertMetadata NLAFastL1TreeInsertUpdate

theorem finish_leaf (D treeBase g row : ℕ) (xs : List Record) (labels : ℕ → ℕ)
    (f : ℕ → ℝ) (active : Finset ℕ) (s : MachineState) (hScene : Scene xs labels)
    (hp : s.pc=5) (hMeta : Metadata D treeBase xs labels f g D row s)
    (hr : row<2^D) (hg : g∈leaves xs.length row 0)
    (hProgress : Progress D xs.length treeBase labels f active (labels g) D s.memory) :
    ∃ ticks final,execute insertProgram ticks s=some final ∧ Halted insertProgram final ∧
      Metadata D treeBase xs labels f g D row final ∧
      Full D xs.length treeBase labels f (insert (labels g) active) final.memory ∧
      (∀ a,a<treeBase+9*nodeIndex D row+3 ∨ treeBase+9*nodeIndex D row+9 ≤ a →
        final.memory a=s.memory a) ∧ ticks ≤ 28 := by
  obtain ⟨t,c,hUpdate,hFetch,hMetaC,hNext,hFoot,ht⟩:=update_node_correct D treeBase g D row xs labels f active s
    hp hMeta le_rfl hr (by simpa using hg) hScene.injective hProgress
  have hEnd : ¬c.indices 114502<c.indices 114501:=by
    rw [hMetaC.index,hMetaC.limit]
    simp only [nodeIndex]
    omega
  have hGuard:=guard_false c hFetch hEnd
  refine ⟨t+1,{c with pc:=59},?_,halted _ rfl,metadata_pc hMetaC 59,
    progress_final D xs.length treeBase labels f active (labels g) c.memory hNext,hFoot,by omega⟩
  rw [execute_add,hUpdate,Option.bind_some]
  exact hGuard

end NLAFastL1TreeInsertLeaf
end
