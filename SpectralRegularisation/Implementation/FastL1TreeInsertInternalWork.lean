module

public import SpectralRegularisation.Implementation.FastL1TreeInsertUpdateWork
public import SpectralRegularisation.Implementation.FastL1TreeInsertGuideMetadataWork

@[expose] public section

/-! One full internal descent iteration: actual node update, charged
internal/leaf guard and actual child guide. It changes only the current
node's dynamic fields and costs at most forty-four ordinary operations. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeInsertInternal
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TreeShape NLAFastL1TreeMeaning
  NLAFastL1TreeInsertProgram NLAFastL1TreeInsertMetadata NLAFastL1TreeInsertUpdate
  NLAFastL1TreeInsertGuideMetadata

theorem internal_step (D treeBase g d row : ℕ) (xs : List Record) (labels : ℕ → ℕ)
    (f : ℕ → ℝ) (active : Finset ℕ) (s : MachineState) (hScene : Scene xs labels)
    (hp : s.pc=5) (hMeta : Metadata D treeBase xs labels f g d row s)
    (hd : d<D) (hr : row<2^d) (hg : g∈leaves xs.length row (D-d))
    (hProgress : Progress D xs.length treeBase labels f active (labels g) d s.memory) :
    ∃ ticks childRow final,execute insertProgram ticks s=some final ∧ final.pc=5 ∧
      childRow<2^(d+1) ∧ Metadata D treeBase xs labels f g (d+1) childRow final ∧
      g∈leaves xs.length childRow (D-(d+1)) ∧
      Progress D xs.length treeBase labels f active (labels g) (d+1) final.memory ∧
      (∀ a,a<treeBase+9*nodeIndex d row+3 ∨ treeBase+9*nodeIndex d row+9 ≤ a →
        final.memory a=s.memory a) ∧ ticks ≤ 44 := by
  obtain ⟨tu,c,hUpdate,hFetch,hMetaC,hNext,hFoot,htU⟩:=update_node_correct D treeBase g d row xs labels f active s
    hp hMeta hd.le hr hg hScene.injective hProgress
  have hBranch : c.indices 114502<c.indices 114501:=by
    rw [hMetaC.index,hMetaC.limit]
    exact (internal_iff D d row hd.le hr).mpr hd
  have hGuard:=guard_true c hFetch hBranch
  obtain ⟨tg,childRow,final,hGuide,hpc,hRow,hMetaFinal,hMember,hMemory,htG⟩:=
    guide_metadata_correct D treeBase g d row xs labels f {c with pc:=42} hScene rfl
      (metadata_pc hMetaC 42) hd hr hg
  refine ⟨tu+1+tg,childRow,final,?_,hpc,hRow,hMetaFinal,hMember,?_,?_,by omega⟩
  · rw [show tu+1+tg=tu+(1+tg) by omega,execute_add,hUpdate,Option.bind_some,
      execute_add,hGuard,Option.bind_some]
    exact hGuide
  · rw [hMemory]
    exact hNext
  · intro a ha
    exact (congrFun hMemory a).trans (hFoot a ha)

end NLAFastL1TreeInsertInternal
end
