module

public import SpectralRegularisation.Implementation.RootOldPoleDirectionProductsDataWork
public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationAllocatedTransposeWork
public import SpectralRegularisation.Implementation.RootSeedPrefixTargetDataWork

@[expose] public section

/-! Attributed exact matrix/vector word bridges and clock arithmetic.
No execution state or product is supplied to the eventual endpoint. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleDirectionProductsGeometry
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLAIndividualMatrixVector

theorem vector_prefix (n base frontier : ℕ) (before after : ℕ → ℝ)
    (hSpan : base+2*n ≤ frontier) (hm : ∀ a,a < frontier → after a=before a) :
    readVector n after base=readVector n before base := by
  funext j
  exact NLARootSeedPrefixTargetData.word_prefix n base frontier before after hSpan hm j.val j.is_lt

theorem matrix_transpose (n source output : ℕ) (before after : ℕ → ℝ)
    (h : ∀ c,c < n → ∀ i,i < n →
      NLAToomStridedGather.complexWord after output (n*c+i)=
        NLAToomStridedGather.complexWord before source (n*i+c)) :
    readMatrix after output n=(readMatrix before source n).transpose :=
  NLARootSeedColumnNormalizationAllocatedTranspose.matrix_transpose n source output before after h

theorem clock_bound (n t : ℕ)
    (ht : t ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock n n+
      2*NLAOrdinaryRectangularProductProgram.clock 1 n+80) : t ≤ 300*(n+1)^2 := by
  have hm:=(column_clock n).1
  dsimp only [NLAOrdinaryRectangularTransposeProgram.transposeClock] at ht
  rw [hm] at ht
  nlinarith

end NLARootOldPoleDirectionProductsGeometry
end
