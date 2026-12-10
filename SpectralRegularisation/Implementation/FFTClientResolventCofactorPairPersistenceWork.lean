module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairPersistenceWork; original source SHA256
4020fa83716bef6996406a06ad1251adfd9691b3163ce4602172c141271ffdc1. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairAdjointWork
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairRightWork
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairLeftWork
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairReturnWork
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairWordFramesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairPersistence
open Matrix DeterministicSpectralRegularisation NLAPolynomialDegree NLARectangularCropRoot
open NLAFFTClientResolventCofactorPairGeometry NLAFFTClientResolventCofactorPairWordFrames NLAFFTClientResolventQueryCofactorFrames

theorem after_left_prefix (radix n r s lambda Q F S queries count B tl : ℕ) (b c final : MachineState)
    (hL : NLAFFTClientResolventCofactorPairLeft.Output radix n r s lambda Q F S queries count B tl b c)
    (hReturn : NLAFFTClientResolventCofactorPairReturn.Output radix n r s count S B c final) :
    ∀x,x<rightEnd radix n r s count S B → final.memory x=b.memory x := by
  intro x hx
  exact (congrFun hReturn.memory x).trans (hL.memory x (Or.inl hx))

theorem after_calls_prefix (radix n r s lambda Q F S queries count B tr tl : ℕ) (a b c final : MachineState)
    (hR : NLAFFTClientResolventCofactorPairRight.Output radix n r s lambda Q F S queries count B tr a b)
    (hL : NLAFFTClientResolventCofactorPairLeft.Output radix n r s lambda Q F S queries count B tl b c)
    (hReturn : NLAFFTClientResolventCofactorPairReturn.Output radix n r s count S B c final) :
    ∀x,x<adjointEnd n s S B → final.memory x=a.memory x := by
  have he:=adjointEnd_le_rightEnd radix n r s count S B
  intro x hx
  exact (after_left_prefix radix n r s lambda Q F S queries count B tl b c final hL hReturn x (by omega)).trans
    (hR.memory x (Or.inl hx))

theorem memory_final (radix n r s lambda Q F S queries count B ta tr tl : ℕ)
    (initial a b c final : MachineState)
    (hA : NLAFFTClientResolventCofactorPairAdjoint.Output radix n r s lambda Q F S queries count B ta initial a)
    (hR : NLAFFTClientResolventCofactorPairRight.Output radix n r s lambda Q F S queries count B tr a b)
    (hL : NLAFFTClientResolventCofactorPairLeft.Output radix n r s lambda Q F S queries count B tl b c)
    (hReturn : NLAFFTClientResolventCofactorPairReturn.Output radix n r s count S B c final) :
    ∀x,x<B ∨ finalEnd radix n r s count S B ≤ x → final.memory x=initial.memory x := by
  have hBA:=base_le_adjointEnd n s S B
  have hAR:=adjointEnd_le_rightEnd radix n r s count S B
  have hRE:=rightEnd_le_finalEnd radix n r s count S B
  intro x hx
  rcases hx with hx|hx
  · exact (congrFun hReturn.memory x).trans ((hL.memory x (Or.inl (by omega))).trans
      ((hR.memory x (Or.inl (by omega))).trans (hA.memory x (Or.inl hx))))
  · exact (congrFun hReturn.memory x).trans ((hL.memory x (Or.inr hx)).trans
      ((hR.memory x (Or.inr (by omega))).trans (hA.memory x (Or.inr (by omega)))))

theorem readRect_congr_prefix (rows cols base bound : ℕ) (memory original : ℕ→ℝ)
    (he : base+2*rows*cols ≤ bound) (hm : ∀x,x<bound → memory x=original x) :
    readRect memory base rows cols=readRect original base rows cols := by
  apply Matrix.ext
  intro i j
  change readComplex memory base (cols*i.val+j.val)=readComplex original base (cols*i.val+j.val)
  have hi : cols*i.val+j.val < rows*cols := by
    simpa only [Nat.mul_comm] using flat_index_lt rows cols i.val j.val i.isLt j.isLt
  exact readComplex_before memory original base (rows*cols) bound (cols*i.val+j.val)
    (by simpa only [Nat.mul_assoc] using he) hi hm

theorem adjoint_final (radix n r s lambda Q F S queries count B ta tr tl : ℕ)
    (initial a b c final : MachineState)
    (hA : NLAFFTClientResolventCofactorPairAdjoint.Output radix n r s lambda Q F S queries count B ta initial a)
    (hR : NLAFFTClientResolventCofactorPairRight.Output radix n r s lambda Q F S queries count B tr a b)
    (hL : NLAFFTClientResolventCofactorPairLeft.Output radix n r s lambda Q F S queries count B tl b c)
    (hReturn : NLAFFTClientResolventCofactorPairReturn.Output radix n r s count S B c final) :
    readRect final.memory B s n=(readRect initial.memory S n s)ᴴ := by
  have he : B+2*s*n ≤ adjointEnd n s S B := by
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using adjoint_output_end n s S B
  exact (readRect_congr_prefix s n B (adjointEnd n s S B) final.memory a.memory he
    (after_calls_prefix radix n r s lambda Q F S queries count B tr tl a b c final hR hL hReturn)).trans hA.adjoint

end NLAFFTClientResolventCofactorPairPersistence
