module

public import SpectralRegularisation.Implementation.RootBatchRankLayoutLengthsWork
public import SpectralRegularisation.Implementation.RootBatchRankLayoutInitializeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.RankStorage
open DeterministicSpectralRegularisation
theorem Sizes.fieldWidth {b : MachineState}{n r l : ℕ}(sz : Sizes b.indices n r l) (x : Field)(hx : x∈compactFields) : b.indices x.2=numericWidth n r l x.2 := by
    rcases (show x=(187170,194061) ∨ x=(187171,194062) ∨ x=(187173,194063) ∨ x=(187172,194064) ∨
      x=(113711,194062) ∨ x=(113712,194064) ∨ x=(140017,194061) ∨ x=(187480,180000) ∨ x=(187481,180000) by
        simpa only [compactFields,List.mem_cons,List.not_mem_nil,or_false] using hx) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact sz.nodes
    · exact sz.right
    · exact sz.core
    · exact sz.left
    · exact sz.right
    · exact sz.left
    · exact sz.nodes
    · exact sz.n0
    · exact sz.n0
end NLARootBatch.RankStorage
end
