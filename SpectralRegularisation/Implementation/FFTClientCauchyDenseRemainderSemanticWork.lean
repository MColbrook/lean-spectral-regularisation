module

/- Attributed source port of CauchyDenseRemainderSemanticWork; original pinned source SHA256 09d39aa0138370be37926613c803f58b300c13df2d844b38befdd0d7193e9af4. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDensePreparationExecutionWork
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseRemainderCopyWork
public import SpectralRegularisation.Implementation.CauchyBatchedProductWork

@[expose] public section

noncomputable section
namespace NLAFFTClientCauchyDenseRemainderSemantic
open DeterministicSpectralRegularisation NLAFFTClientPolynomialCoefficientArrayView
open NLACauchyDenseLayout NLAFFTClientCauchyDenseProgram NLAFFTClientCauchyDensePreparationData NLAFFTClientCauchyDenseCanonicalData
open scoped BigOperators

def modulus (n b : ℕ) (original : MachineState) : Polynomial ℂ :=
 NLACauchyPolynomialReduction.nodePolynomial (fun j : Fin n=>NLAPolynomialDegree.readComplex original.memory b j.val)

theorem modulus_monic (n b : ℕ) (original : MachineState) : (modulus n b original).Monic :=
 NLACauchyPolynomialReduction.nodePolynomial_monic _

theorem modulus_degree (n b : ℕ) (original : MachineState) : (modulus n b original).natDegree=n :=
 NLACauchyBatchedProduct.nodePolynomial_natDegree _

theorem prepared_remainder (n w r a b U V B output base : ℕ) (original s : MachineState)
 (h : Prepared n w r a b U V B output base original s) (row : Fin r) :
 NLAFFTClientBatchedGeneralQRemainderProductSource.remainderPolynomial (remainderLayout n w r base) (modulus n b original) s.memory row=
 NLACauchyPolynomialReduction.modularSum
  (fun i : Fin n=>NLAPolynomialDegree.readComplex original.memory a i.val)
  (fun j : Fin n=>NLAPolynomialDegree.readComplex original.memory b j.val)
  (rawMatrix original.memory U n w) (rawMatrix original.memory V w n) (rawMatrix original.memory B n r) row := by
 dsimp only [NLAFFTClientBatchedGeneralQRemainderProductSource.remainderPolynomial,remainderLayout,
  NLACauchyPolynomialReduction.modularSum,NLACauchyPolynomialReduction.weightedRemainder,modulus]
 apply Finset.sum_congr rfl
 intro l hl
 rw [h.left_rows l,h.right_rows l,h.rhs_rows row]

theorem copied_rows (source target : ℕ → ℝ) (sourceBase output rows count row : ℕ) (hr : row<rows)
 (h : ∀ i,i<rows*count → NLAPolynomialDegree.readComplex target output i=NLAPolynomialDegree.readComplex source sourceBase i) :
 rowPolynomial target output count row=rowPolynomial source sourceBase count row := by
 apply NLAFFTClientBatchedGeneralQQuotientSource.row_eq_of_words target output count row (rowPolynomial source sourceBase count row)
  (row_degree source sourceBase count row)
 intro i hi
 rw [row_coefficient source sourceBase count row i hi]
 apply h
 have hm:=Nat.mul_le_mul_right count (Nat.succ_le_iff.mpr hr)
 nlinarith

theorem stored_modulus (n w r a b U V B output base : ℕ) (original s : MachineState)
 (hWords : ∀ i,i<n+1 → NLAPolynomialDegree.readComplex s.memory (nodePolynomial n w r base) i=(modulus n b original).coeff i) :
 rowPolynomial s.memory (nodePolynomial n w r base) (n+1) 0=modulus n b original := by
 apply NLAFFTClientBatchedGeneralQQuotientSource.row_eq_of_words s.memory (nodePolynomial n w r base) (n+1) 0 (modulus n b original)
 · rw [Polynomial.degree_eq_natDegree (modulus_monic n b original).ne_zero,modulus_degree]
   exact_mod_cast Nat.lt_succ_self n
 · intro i hi
   simpa only [Nat.zero_mul,Nat.zero_add] using hWords i hi

end NLAFFTClientCauchyDenseRemainderSemantic
end
