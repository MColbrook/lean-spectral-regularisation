module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventStoredSourceDataWork; original source SHA256
d47b99bc9a59a72915ee4b06c2c7992242653ffcfd0b564fe022d9718f65ad22. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorMeaningWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventStoredSourceData
open Matrix DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAResolventTrueVectors

def vectorWords (n : ℕ) (memory : ℕ→ℝ) (base : ℕ) : Fin n→ℂ :=
  fun i=>readComplex memory base i.val

def matrixWords (rows cols : ℕ) (memory : ℕ→ℝ) (base : ℕ) :
    Matrix (Fin rows) (Fin cols) ℂ := fun i j=>readComplex memory base (i.val*cols+j.val)

structure SourceWords {n r s : ℕ} (D : SourceData n r s) (lambda Q F SH : ℕ)
    (memory : ℕ→ℝ) : Prop where
  eigenvalues : vectorWords n memory lambda=D.eigenvals
  rightFactor : matrixWords n r memory Q=D.Q
  middleFactor : matrixWords r s memory F=D.F
  leftFactor : matrixWords s n memory SH=D.Sᴴ

theorem eigenvalue_word {n r s : ℕ} (D : SourceData n r s) (lambda Q F SH : ℕ)
    (memory : ℕ→ℝ) (h : SourceWords D lambda Q F SH memory) (i : Fin n) :
    readComplex memory lambda i.val=D.eigenvals i := congrFun h.eigenvalues i

theorem Q_word {n r s : ℕ} (D : SourceData n r s) (lambda Q F SH : ℕ)
    (memory : ℕ→ℝ) (h : SourceWords D lambda Q F SH memory) (i : Fin n) (j : Fin r) :
    readComplex memory Q (i.val*r+j.val)=D.Q i j := congrFun (congrFun h.rightFactor i) j

theorem F_word {n r s : ℕ} (D : SourceData n r s) (lambda Q F SH : ℕ)
    (memory : ℕ→ℝ) (h : SourceWords D lambda Q F SH memory) (i : Fin r) (j : Fin s) :
    readComplex memory F (i.val*s+j.val)=D.F i j := congrFun (congrFun h.middleFactor i) j

theorem SH_word {n r s : ℕ} (D : SourceData n r s) (lambda Q F SH : ℕ)
    (memory : ℕ→ℝ) (h : SourceWords D lambda Q F SH memory) (i : Fin s) (j : Fin n) :
    readComplex memory SH (i.val*n+j.val)=D.Sᴴ i j := congrFun (congrFun h.leftFactor i) j

end NLAFFTClientResolventStoredSourceData
