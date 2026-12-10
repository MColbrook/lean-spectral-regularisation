module

/- Attributed actual stored-vector consumer port of StoredCandidateGeometryWork; original
strict source SHA256 cf9e8a6615a91e2e6a97e3184225b3cdc0e4f1e308a30693c53f2c4c43ed73a9.
Actual Cauchy calls use the proved fixed32-capable quotient-FFT backend; internal K is
explicit>=32. All runtime n/r/s, source spans, node injectivities/Away, physical values and
original prefix-only memory/REAL41/Nat58500 frames are retained. Returned scratchStart is
not an above-scratch end bound. -/
public import SpectralRegularisation.Implementation.CauchyDenseDomainWork
public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidateGeometry

def gap (n r s : ℕ) : ℕ := 2*(n+r+s+1)
def cofactorTranspose (n r s B : ℕ) : ℕ := B+gap n r s
def qTranspose (n r s B : ℕ) : ℕ := cofactorTranspose n r s B+2*n*r+gap n r s
def xTranspose (n r s B : ℕ) : ℕ := qTranspose n r s B+2*n*r+gap n r s
def rightProduct (n r s B : ℕ) : ℕ := xTranspose n r s B+2*n*n+gap n r s
def rightOutput (n r s B : ℕ) : ℕ := rightProduct n r s B+2*n*n+gap n r s
def leftOutput (n r s B : ℕ) : ℕ := rightOutput n r s B+2*n*n+gap n r s
def scratchBase (n r s B : ℕ) : ℕ := leftOutput n r s B+2*n*n+gap n r s

theorem ordered (n r s B : ℕ) :
    B≤cofactorTranspose n r s B ∧
    cofactorTranspose n r s B+2*n*r≤qTranspose n r s B ∧
    qTranspose n r s B+2*n*r≤xTranspose n r s B ∧
    xTranspose n r s B+2*n*n≤rightProduct n r s B ∧
    rightProduct n r s B+2*n*n≤rightOutput n r s B ∧
    rightOutput n r s B+2*n*n≤leftOutput n r s B ∧
    leftOutput n r s B+2*n*n≤scratchBase n r s B := by
  dsimp [cofactorTranspose,qTranspose,xTranspose,rightProduct,rightOutput,leftOutput,scratchBase]
  omega

theorem original_transposes_separated (n r s C Q X B : ℕ)
    (hC : C+2*r*n≤B) (hQ : Q+2*n*r≤B) (hX : X+2*n*n≤B) :
    NLAOrdinaryRectangularTransposeData.Separated r n C (cofactorTranspose n r s B) ∧
    NLAOrdinaryRectangularTransposeData.Separated n r Q (qTranspose n r s B) ∧
    NLAOrdinaryRectangularTransposeData.Separated n n X (xTranspose n r s B) := by
  refine ⟨Or.inr ?_,Or.inr ?_,Or.inr ?_⟩ <;>
    dsimp [cofactorTranspose,qTranspose,xTranspose,gap] <;> nlinarith

theorem right_transpose_separated (n r s B : ℕ) :
    NLAOrdinaryRectangularTransposeData.Separated n n (rightProduct n r s B) (rightOutput n r s B) := by
  right
  dsimp [rightOutput,gap]
  nlinarith

theorem persistent_bounds (n r s B : ℕ) :
    cofactorTranspose n r s B+2*n*r≤scratchBase n r s B ∧
    qTranspose n r s B+2*r*n≤scratchBase n r s B ∧
    xTranspose n r s B+2*n*n≤scratchBase n r s B ∧
    rightProduct n r s B+2*n*n≤scratchBase n r s B ∧
    rightOutput n r s B+2*n*n≤scratchBase n r s B ∧
    leftOutput n r s B+2*n*n≤scratchBase n r s B ∧ B≤scratchBase n r s B := by
  dsimp [cofactorTranspose,qTranspose,xTranspose,rightProduct,rightOutput,leftOutput,scratchBase]
  constructor
  · omega
  constructor
  · nlinarith
  omega

theorem right_sources_before (n r s lambda z B : ℕ)
    (hlambda : lambda+2*n≤B) (hz : z+2*n≤B) :
    NLACauchyDenseDomain.SourcesBefore n r n z lambda
      (cofactorTranspose n r s B) (qTranspose n r s B) (xTranspose n r s B)
      (rightProduct n r s B) (scratchBase n r s B) := by
  obtain ⟨hC,hQ,hX,hP,hR,hL,hB⟩:=persistent_bounds n r s B
  exact ⟨hz.trans hB,hlambda.trans hB,hC,hQ,hX,hP⟩

theorem left_sources_before (n r s lambda z L SH W B : ℕ)
    (hlambda : lambda+2*n≤B) (hz : z+2*n≤B)
    (hL : L+2*n*s≤B) (hSH : SH+2*s*n≤B) (hW : W+2*n*n≤B) :
    NLACauchyDenseDomain.SourcesBefore n s n z lambda L SH W (leftOutput n r s B)
      (scratchBase n r s B) := by
  obtain ⟨hC,hQ,hX,hP,hR,hOut,hB⟩:=persistent_bounds n r s B
  exact ⟨hz.trans hB,hlambda.trans hB,hL.trans hB,hSH.trans hB,hW.trans hB,hOut⟩

end NLAFFTClientStoredCandidateGeometry
