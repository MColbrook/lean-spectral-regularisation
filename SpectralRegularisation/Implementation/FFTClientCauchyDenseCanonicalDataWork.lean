module

/- Attributed source port of CauchyDenseCanonicalDataWork; original pinned source SHA256 02a995dc7703ae8714e1e2044cd714b3591486564e6868828a20e18a1dfbedf8. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.CauchyRightWeightedProductWork
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeInterpolationInvariantWork
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeWeightedInvariantWork
public import SpectralRegularisation.Implementation.FFTClientCauchyNodeProductExecutionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientCauchyDenseCanonicalData
open Polynomial Matrix NLAPolynomialDegree

def leftMatrix (memory : ℕ → ℝ) (source n w : ℕ) : Matrix (Fin n) (Fin w) ℂ :=
 fun i l=>readComplex memory source (l.val*n+i.val)
def rightMatrix (memory : ℕ → ℝ) (source w n : ℕ) : Matrix (Fin w) (Fin n) ℂ :=
 fun l j=>readComplex memory source (l.val*n+j.val)
def rhsMatrix (memory : ℕ → ℝ) (source n r : ℕ) : Matrix (Fin n) (Fin r) ℂ :=
 fun i j=>readComplex memory source (j.val*n+i.val)
def rawMatrix (memory : ℕ → ℝ) (source rows cols : ℕ) : Matrix (Fin rows) (Fin cols) ℂ :=
 fun i j=>readComplex memory source (i.val*cols+j.val)

theorem left_row (n w source : ℕ) (nodes : ℕ → ℂ) (memory : ℕ → ℝ)
 (hNodes : Set.InjOn nodes (↑(Finset.range n))) (l : Fin w) :
 NLAFFTClientBatchedNodeInterpolationInvariant.rowInterpolant n source l.val nodes memory=
 NLACauchyPolynomialReduction.leftPolynomial (fun i : Fin n=>nodes i.val) (leftMatrix memory source n w) l := by
 exact NLACauchyNodeArrayAlgebra.scalar_interpolant_eq n nodes
  (NLAFFTClientBatchedNodeInterpolationInvariant.rowValues memory source n l.val) hNodes

theorem rhs_row (n r source : ℕ) (nodes : ℕ → ℂ) (memory : ℕ → ℝ)
 (hNodes : Set.InjOn nodes (↑(Finset.range n))) (j : Fin r) :
 NLAFFTClientBatchedNodeInterpolationInvariant.rowInterpolant n source j.val nodes memory=
 NLACauchyPolynomialReduction.rhsPolynomial (fun i : Fin n=>nodes i.val) (rhsMatrix memory source n r) j := by
 exact NLACauchyNodeArrayAlgebra.scalar_interpolant_eq n nodes
  (NLAFFTClientBatchedNodeInterpolationInvariant.rowValues memory source n j.val) hNodes

theorem right_row (n w source : ℕ) (nodes : ℕ → ℂ) (memory : ℕ → ℝ)
 (hNodes : Set.InjOn nodes (↑(Finset.range n))) (l : Fin w) :
 NLAFFTClientBatchedNodeWeightedInvariant.rowInterpolant n source l.val nodes memory=
 NLACauchyPolynomialReduction.rightPolynomial (fun i : Fin n=>nodes i.val) (rightMatrix memory source w n) l := by
 exact (NLACauchyRightWeightedProduct.rightPolynomial_eq_weightedProduct n w nodes
  (fun l i=>readComplex memory source (l.val*n+i)) hNodes l).symm

theorem product_views (n : ℕ) (nodes : ℕ → ℂ) :
 NLAPolynomialProductTreeProduct.pointProduct n nodes=NLAPolynomialInterpolationAlgebra.pointProduct n nodes := by rfl

theorem node_polynomial_eq_tree (n : ℕ) (nodes : ℕ → ℂ) :
 NLACauchyPolynomialReduction.nodePolynomial (fun i : Fin n=>nodes i.val)=
 NLAPolynomialProductTreeProduct.pointProduct n nodes := by
 rw [product_views]
 exact NLACauchyNodeArrayAlgebra.node_polynomial_eq n nodes

theorem transpose_left (original memory : ℕ → ℝ) (source transposed n w : ℕ)
 (h : ∀ l : Fin w,∀ i : Fin n,readComplex memory transposed (n*l.val+i.val)=readComplex original source (w*i.val+l.val)) :
 leftMatrix memory transposed n w=rawMatrix original source n w := by
 funext i l
 simpa only [leftMatrix,rawMatrix,Nat.mul_comm] using h l i

theorem transpose_rhs (original memory : ℕ → ℝ) (source transposed n r : ℕ)
 (h : ∀ j : Fin r,∀ i : Fin n,readComplex memory transposed (n*j.val+i.val)=readComplex original source (r*i.val+j.val)) :
 rhsMatrix memory transposed n r=rawMatrix original source n r := by
 funext i j
 simpa only [rhsMatrix,rawMatrix,Nat.mul_comm] using h j i

end NLAFFTClientCauchyDenseCanonicalData
end
