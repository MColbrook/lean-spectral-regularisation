module

public import SpectralRegularisation.Implementation.RootAssemblyMomentConditionalGramWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open NLARootBatch.MomentGeometry
open scoped BigOperators
def labelSpace {k:ℕ}(x:Fin k→ℂ)(h j:ℕ):ℕ:=if jl:j<k then conditionalSpace x h ⟨j,jl⟩ else 0
def spentAt {k:ℕ}(x:Fin k→ℂ)(h j:ℕ):ℕ:=
  (∑g∈Finset.range h,∑i∈Finset.range k,labelSpace x g i)+(∑i∈Finset.range j,labelSpace x h i)
theorem spent_initial {k:ℕ}(x:Fin k→ℂ):spentAt x 0 0=0:=by simp [spentAt]
theorem spent_rank {k:ℕ}(x:Fin k→ℂ)(h:ℕ)(i:Fin k):
    spentAt x h (i.val+1)=spentAt x h i.val+conditionalSpace x h i:=by
  simp [spentAt,Finset.sum_range_succ,labelSpace,i.isLt,Nat.add_assoc]
theorem spent_level {k:ℕ}(x:Fin k→ℂ)(h:ℕ):spentAt x (h+1) 0=spentAt x h k:=by
  simp [spentAt,Finset.sum_range_succ]
end NLARootBatch.MomentConstruction
end
