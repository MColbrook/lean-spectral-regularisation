module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairGeometryWork; original source SHA256
8e70e1ee5a179c284e9934f681a04b4563acb0d17f367d2c6ebfe48f80942497. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorFramesWork
public import SpectralRegularisation.Implementation.RectangularTransposeRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairGeometry

def adjointEnd (n s S B : ℕ) : ℕ := NLARectangularConjugateTranspose.workspaceEnd n s S B

def rightBase (radix n r s count S B : ℕ) : ℕ :=
  NLAFFTClientResolventQueryCofactorGeometry.vectorBase true radix n r count (adjointEnd n s S B)

def rightEnd (radix n r s count S B : ℕ) : ℕ :=
  NLAFFTClientResolventQueryCofactorGeometry.finalEnd true radix n r count (adjointEnd n s S B)

def leftBase (radix n r s count S B : ℕ) : ℕ :=
  NLAFFTClientResolventQueryCofactorGeometry.vectorBase false radix n s count (rightEnd radix n r s count S B)

def finalEnd (radix n r s count S B : ℕ) : ℕ :=
  NLAFFTClientResolventQueryCofactorGeometry.finalEnd false radix n s count (rightEnd radix n r s count S B)

theorem adjointEnd_eq (n s S B : ℕ) : adjointEnd n s S B=S+B+2*n*s+4*(n+s)^2 := by
  simp only [adjointEnd,NLARectangularConjugateTranspose.workspaceEnd,
    NLARectangularConjugateTranspose.transposeBase,NLARectangularConjugateTranspose.freshBase,
    NLARectangularConjugateTranspose.side]
  ring

theorem adjoint_output_end (n s S B : ℕ) : B+2*n*s ≤ adjointEnd n s S B := by
  rw [adjointEnd_eq]
  omega

theorem base_le_adjointEnd (n s S B : ℕ) : B ≤ adjointEnd n s S B := by
  have h:=adjoint_output_end n s S B
  omega

theorem adjointEnd_le_rightEnd (radix n r s count S B : ℕ) :
    adjointEnd n s S B ≤ rightEnd radix n r s count S B :=
  (NLAFFTClientResolventQueryCofactorFrames.base_le_smallEnd radix n r count (adjointEnd n s S B)).trans
    (NLAFFTClientResolventQueryCofactorGeometry.smallEnd_le_final true radix n r count (adjointEnd n s S B))

theorem rightEnd_le_finalEnd (radix n r s count S B : ℕ) :
    rightEnd radix n r s count S B ≤ finalEnd radix n r s count S B :=
  (NLAFFTClientResolventQueryCofactorFrames.base_le_smallEnd radix n s count (rightEnd radix n r s count S B)).trans
    (NLAFFTClientResolventQueryCofactorGeometry.smallEnd_le_final false radix n s count (rightEnd radix n r s count S B))

end NLAFFTClientResolventCofactorPairGeometry
