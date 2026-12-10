module

/- Attributed actual stored-vector consumer port of StoredCandidateMeaningWork; original
strict source SHA256 b6239e37a86d541fdce6033d67cd2fb8eff36f6eff5177a5bc4f80ffbd0e861f.
Actual Cauchy calls use the proved fixed32-capable quotient-FFT backend; internal K is
explicit>=32. All runtime n/r/s, source spans, node injectivities/Away, physical values and
original prefix-only memory/REAL41/Nat58500 frames are retained. Returned scratchStart is
not an above-scratch end bound. -/
public import SpectralRegularisation.Implementation.FFTClientStoredCandidatePreparationWork
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateTailDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidateMeaning
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientCauchyDenseCanonicalData
open NLAFFTClientStoredCandidateAlgebra NLAFFTClientStoredCandidateGeometry NLAFFTClientStoredCandidateTailData
open NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMatrixPrefix
variable {q R : ℕ}

theorem preparation_prefix (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (n r s lambda z Q C L SH X W B ticks : ℕ) (a b : MachineState)
    (h : NLAFFTClientStoredCandidatePreparation.Output K scheme n r s lambda z Q C L SH X W B ticks a b) :
    Prefix B a b := fun x hx=>h.memory x (Or.inl hx)

theorem right_value_from_preparation (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (n r s lambda z Q C L SH X W B ticks : ℕ) (a b : MachineState)
    (h : NLAFFTClientStoredCandidatePreparation.Output K scheme n r s lambda z Q C L SH X W B ticks a b)
    (hlambda : lambda+2*n ≤ B) (hz : z+2*n ≤ B) :
    rightValue n r s lambda z B b.memory=
      rightCandidate (fun i : Fin n=>readComplex a.memory lambda i.val)
        (fun i : Fin n=>readComplex a.memory z i.val)
        (rawMatrix a.memory Q n r) (rawMatrix a.memory C r n) (rawMatrix a.memory X n n) := by
  have hp:=preparation_prefix K scheme _ _ _ _ _ _ _ _ _ _ _ _ _ a b h
  have ha:=nodeVector_prefix B lambda n a b hp hlambda
  have hz':=nodeVector_prefix B z n a b hp hz
  have hC : rawMatrix b.memory (cofactorTranspose n r s B) n r=(rawMatrix a.memory C r n).transpose := by
    apply Matrix.ext
    exact h.cofactorWords
  have hQ : rawMatrix b.memory (qTranspose n r s B) r n=(rawMatrix a.memory Q n r).transpose := by
    apply Matrix.ext
    exact h.qWords
  have hX : rawMatrix b.memory (xTranspose n r s B) n n=(rawMatrix a.memory X n n).transpose := by
    apply Matrix.ext
    exact h.xWords
  unfold rightValue rightCandidate
  rw [ha,hz',hC,hQ,hX]

theorem left_value_from_preparation (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (n r s lambda z Q C L SH X W B ticks : ℕ) (a b : MachineState)
    (h : NLAFFTClientStoredCandidatePreparation.Output K scheme n r s lambda z Q C L SH X W B ticks a b)
    (hlambda : lambda+2*n ≤ B) (hz : z+2*n ≤ B)
    (hL : L+2*n*s ≤ B) (hSH : SH+2*s*n ≤ B) (hW : W+2*n*n ≤ B) :
    leftValue n s lambda z L SH W b.memory=
      leftCandidate (fun i : Fin n=>readComplex a.memory lambda i.val)
        (fun i : Fin n=>readComplex a.memory z i.val)
        (rawMatrix a.memory L n s) (rawMatrix a.memory SH s n) (rawMatrix a.memory W n n) := by
  have hp:=preparation_prefix K scheme _ _ _ _ _ _ _ _ _ _ _ _ _ a b h
  have ha:=nodeVector_prefix B lambda n a b hp hlambda
  have hz':=nodeVector_prefix B z n a b hp hz
  have hl:=rawMatrix_prefix B L n s a b hp hL
  have hs:=rawMatrix_prefix B SH s n a b hp hSH
  have hw:=rawMatrix_prefix B W n n a b hp hW
  unfold leftValue leftCandidate
  rw [ha,hz',hl,hs,hw]

end NLAFFTClientStoredCandidateMeaning
