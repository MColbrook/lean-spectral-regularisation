module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairSourceCongruenceWork; original source SHA256
bed950decb2fa44825485359d1b737d3e4be60d43d92638a166758ff5e2e097d. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairValueFramesWork
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairGeometryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairSourceCongruence
open NLAFFTClientResolventCofactorPairGeometry NLAFFTClientResolventCofactorPairValueFrames
open NLAFFTClientResolventQueryCofactorMeaning NLAFFTClientResolventQueryProductProgram

theorem right_small_congr (n r s count queries lambda Q F S B node : ℕ) (memory original : ℕ→ℝ)
    (hn : node<count) (hl : lambda+2*n ≤ B) (hq : queries+2*count ≤ B)
    (hQ : Q+2*n*r ≤ B) (hF : F+2*r*s ≤ B)
    (hm : ∀x,x<adjointEnd n s S B → memory x=original x) :
    smallMatrix true n r s queries lambda F B Q node memory=
      smallMatrix true n r s queries lambda F B Q node original := by
  have he:=base_le_adjointEnd n s S B
  have hFs : F+2*productRows true n r*s ≤ adjointEnd n s S B := by
    simpa [productRows] using hF.trans he
  have hSH : B+2*s*productCols true n r ≤ adjointEnd n s S B := by
    simpa [productCols,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using adjoint_output_end n s S B
  exact smallMatrix_congr_prefix true n r s count queries lambda F B Q node (adjointEnd n s S B)
    memory original hn (hl.trans he) (hq.trans he) hFs hSH (hQ.trans he) hm

theorem left_small_congr (radix n r s count queries lambda Q F S B node : ℕ) (memory original : ℕ→ℝ)
    (hn : node<count) (hl : lambda+2*n ≤ B) (hq : queries+2*count ≤ B)
    (hQ : Q+2*n*r ≤ B) (hF : F+2*r*s ≤ B)
    (hm : ∀x,x<rightEnd radix n r s count S B → memory x=original x) :
    smallMatrix false n s r queries lambda Q F B node memory=
      smallMatrix false n s r queries lambda Q F B node original := by
  have he:=(base_le_adjointEnd n s S B).trans (adjointEnd_le_rightEnd radix n r s count S B)
  have hQs : Q+2*productRows false n s*r ≤ rightEnd radix n r s count S B := by
    simpa [productRows] using hQ.trans he
  have hFs : F+2*r*productCols false n s ≤ rightEnd radix n r s count S B := by
    simpa [productCols] using hF.trans he
  have hSH : B+2*n*s ≤ rightEnd radix n r s count S B :=
    (adjoint_output_end n s S B).trans (adjointEnd_le_rightEnd radix n r s count S B)
  exact smallMatrix_congr_prefix false n s r count queries lambda Q F B node (rightEnd radix n r s count S B)
    memory original hn (hl.trans he) (hq.trans he) hQs hFs hSH hm

end NLAFFTClientResolventCofactorPairSourceCongruence
