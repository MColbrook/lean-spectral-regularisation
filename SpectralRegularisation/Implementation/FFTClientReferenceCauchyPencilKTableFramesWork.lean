module

/- Attributed higher-client port of ReferenceCauchyPencilKTableFramesWork; original guarded
source SHA256 03c000560a87c7134a12bf50654e39cafe3690c9e13a6d85961b992f1a119641. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKTableDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilKTableFrames
open NLAReferenceCauchyPencilLayout

def productEnd (n k B : ℕ) : ℕ:=B+2*k*n
def tableEnd (radix n k B : ℕ) : ℕ:=
  NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n (scratch n k (productEnd n k B))

theorem productEnd_ge (n k B : ℕ) : B≤productEnd n k B := by
  unfold productEnd;omega

theorem scalar_finalEnd_ge (radix n B : ℕ) :
    B≤NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n B := by
  open NLAFFTClientScalarCauchyEvaluationData in
  have hBNode : B≤nodeBase radix n B := by
    have h:=NLAFFTClientScalarCauchyNumeratorSetup.endAddress_ge radix n B
    unfold NLAFFTClientScalarCauchyNumeratorSetup.treeBase at h
    exact (by omega : B≤NLAFFTClientScalarCauchyNumeratorSetup.endAddress radix n B)
  have hBFirst : B≤NLAFFTClientScalarCauchyEvaluationData.firstArena radix n B := by
    unfold NLAFFTClientScalarCauchyEvaluationData.firstArena
    omega
  have hFirstEnd :
      NLAFFTClientScalarCauchyEvaluationData.firstArena radix n B≤
        NLAFFTClientScalarCauchyEvaluationData.firstEnd radix n B :=
    NLAFFTClientScalarCauchyEvaluationSecond.arenaEnd_ge radix
      (NLAFFTClientScalarCauchyEvaluationData.capacity n) (NLAFFTClientScalarCauchyEvaluationData.samples n)
      (NLAFFTClientScalarCauchyEvaluationData.firstArena radix n B)
  have hOutput :
      NLAFFTClientScalarCauchyEvaluationData.firstEnd radix n B≤
        NLAFFTClientScalarCauchyEvaluationData.outputBase radix n B :=
    NLAFFTClientScalarCauchyEvaluationSecond.arenaEnd_ge radix
      (NLAFFTClientScalarCauchyEvaluationData.capacity n) (NLAFFTClientScalarCauchyEvaluationData.samples n)
      (NLAFFTClientScalarCauchyEvaluationData.firstEnd radix n B)
  have hFinal :
      NLAFFTClientScalarCauchyEvaluationData.outputBase radix n B≤
        NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n B := by
    unfold NLAFFTClientScalarCauchyEvaluationData.finalEnd
    omega
  exact hBFirst.trans (hFirstEnd.trans (hOutput.trans hFinal))

theorem scratch_ge_base (n k B : ℕ) : B≤scratch n k B := by
  unfold scratch gatherRight gatherLeft evaluationBase p0Base matrixGapEnd
  omega

theorem tableEnd_ge_productEnd (radix n k B : ℕ) :
    productEnd n k B≤tableEnd radix n k B :=
  (scratch_ge_base n k (productEnd n k B)).trans
    (scalar_finalEnd_ge radix n (scratch n k (productEnd n k B)))

theorem tableEnd_ge_base (radix n k B : ℕ) : B≤tableEnd radix n k B :=
  (productEnd_ge n k B).trans (tableEnd_ge_productEnd radix n k B)

end NLAFFTClientReferenceCauchyPencilKTableFrames
