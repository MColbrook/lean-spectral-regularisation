module

/- Attributed source port of CauchyDensePreparedTransferWork; original pinned source SHA256 6457fa50e130be2ecf1e4939f8775be54b960c7d26ce36da5bee7f606c892f0e. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDensePreparationDataWork

@[expose] public section

namespace NLAFFTClientCauchyDensePreparationData
open DeterministicSpectralRegularisation NLACauchyDenseLayout NLACauchyDenseSetup
open NLAFFTClientCauchyDensePreparedFrame NLAFFTClientCauchyDenseWordFrame NLAFFTClientPolynomialCoefficientArrayView

theorem Prepared.transfer (n w r a b U V B output base : ℕ) (original s t : MachineState)
 (h : Prepared n w r a b U V B output base original s)
 (hc : Cached n w r a b U V B output base t)
 (hm : ∀ x,x<remainderCoefficients n w r base → t.memory x=s.memory x)
 (hi : ∀ i,51000 ≤ i → t.indices i=s.indices i)
 (hr : ∀ i,32 ≤ i → t.registers i=s.registers i) :
 Prepared n w r a b U V B output base original t := by
 have ends : leftPolynomial n w r base+2*(w*n) ≤ remainderCoefficients n w r base ∧
  rightPolynomial n w r base+2*(w*n) ≤ remainderCoefficients n w r base ∧
  rhsPolynomial n w r base+2*(r*n) ≤ remainderCoefficients n w r base ∧
  nodePolynomial n w r base+2*(n+1) ≤ remainderCoefficients n w r base ∧
  base ≤ remainderCoefficients n w r base := by
  dsimp [remainderCoefficients,nodePolynomial,rhsPolynomial,rightPolynomial,leftPolynomial,bTranspose,uTranspose]
  simp only [Nat.mul_assoc]
  omega
 refine ⟨hc,?_,?_,?_,?_,?_,?_,?_⟩
 · intro l
   exact (row_polynomial s.memory t.memory (remainderCoefficients n w r base) (leftPolynomial n w r base) w n l.val hm ends.1 l.isLt).trans (h.left_rows l)
 · intro l
   exact (row_polynomial s.memory t.memory (remainderCoefficients n w r base) (rightPolynomial n w r base) w n l.val hm ends.2.1 l.isLt).trans (h.right_rows l)
 · intro j
   exact (row_polynomial s.memory t.memory (remainderCoefficients n w r base) (rhsPolynomial n w r base) r n j.val hm ends.2.2.1 j.isLt).trans (h.rhs_rows j)
 · intro i hi2
   have he:=ends.2.2.2.1
   exact (before_word s.memory t.memory (remainderCoefficients n w r base) (nodePolynomial n w r base) i hm (by omega)).trans (h.Q_words i hi2)
 · intro x hx
   exact (hm x (hx.trans_le ends.2.2.2.2)).trans (h.memory x hx)
 · intro i hi2
   exact (hi i hi2).trans (h.indices i hi2)
 · intro i hi2
   exact (hr i hi2).trans (h.reals i hi2)

end NLAFFTClientCauchyDensePreparationData
