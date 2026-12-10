module

/- Attributed higher-client port of ReferenceCauchyPencilCharpolyValuesWork; original
guarded source SHA256 85832fe5439e43278f9cca74bd3e4eca7a3694e39a7ce2f58b0a2793f5f7bf6b.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.ReferenceCauchyPencilCharpolyAlgebraWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilValuesDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilCharpolyValues
open NLAPolynomialDegree NLAReferenceCauchyPencilLayout
open NLAReferenceCauchyPencilCharpoly NLAFFTClientReferenceCauchyPencilKTableAlgebra

def lambdaVector (n lambda : ℕ) (memory : ℕ→ℝ) : Fin n→ℂ :=
  fun i=>readComplex memory lambda i.val
def smallMatrix (k K : ℕ) (memory : ℕ→ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j=>readComplex memory K (i.val*k+j.val)
def leftMatrix (n k L : ℕ) (memory : ℕ→ℝ) : Matrix (Fin k) (Fin n) ℂ :=
  fun i j=>readComplex memory L (i.val*n+j.val)
def rightMatrix (n k R : ℕ) (memory : ℕ→ℝ) : Matrix (Fin n) (Fin k) ℂ :=
  fun i j=>readComplex memory R (i.val*k+j.val)
def representedMatrix (n k lambda K L R : ℕ) (memory : ℕ→ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  updatedMatrix n k (lambdaVector n lambda memory) (smallMatrix k K memory)
    (leftMatrix n k L memory) (rightMatrix n k R memory)

theorem left_product_entry (n k K L : ℕ) (memory : ℕ→ℝ) (row : Fin k) (i : Fin n) :
    (smallMatrix k K memory*leftMatrix n k L memory) row i=
      NLAFFTClientReferenceCauchyPencilLeftActionAlgebra.leftAction n k row.val i.val
        (readComplex memory K) (readComplex memory L) := by
  simp only [Matrix.mul_apply,smallMatrix,leftMatrix,
    NLAFFTClientReferenceCauchyPencilLeftActionAlgebra.leftAction]
  exact (Finset.sum_range (fun a=>readComplex memory K (row.val*k+a)*
    readComplex memory L (a*n+i.val))).symm

theorem ks_entry (n k lambda K L R node : ℕ) (memory : ℕ→ℝ) (row col : Fin k) :
    ((smallMatrix k K memory*leftMatrix n k L memory)*
      Matrix.diagonal (fun i=>(NLAScalarCauchyExternalNodes.point (samples n) node-
        lambdaVector n lambda memory i)⁻¹)*rightMatrix n k R memory) row col=
      ksValue n k lambda K L R row.val col.val node memory := by
  let z:=NLAScalarCauchyExternalNodes.point (samples n) node
  change (∑ i : Fin n,
    ((smallMatrix k K memory*leftMatrix n k L memory)*
      Matrix.diagonal (fun i=>(z-lambdaVector n lambda memory i)⁻¹)) row i*
        rightMatrix n k R memory i col)=_
  simp only [Matrix.mul_diagonal,left_product_entry,rightMatrix,lambdaVector]
  change (∑ i : Fin n,
    NLAFFTClientReferenceCauchyPencilLeftActionAlgebra.leftAction n k row.val i.val
      (readComplex memory K) (readComplex memory L)*
        (z-readComplex memory lambda i.val)⁻¹*
          readComplex memory R (i.val*k+col.val))=
    ∑ a ∈ Finset.range k,readComplex memory K (row.val*k+a)*
      NLAFFTClientReferenceCauchyPencilLeftActionAlgebra.entry n k a col.val
        (readComplex memory lambda) (readComplex memory L) (readComplex memory R) z
  rw [←NLAFFTClientReferenceCauchyPencilLeftActionAlgebra.cauchy_left_action
    n k row.val col.val (readComplex memory lambda) (readComplex memory K)
      (readComplex memory L) (readComplex memory R) z]
  simp only [NLAScalarCauchyNumeratorAlgebra.cauchySum]
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem pointProduct_eval (n lambda : ℕ) (memory : ℕ→ℝ) (z : ℂ) :
    (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex memory lambda)).eval z=
      ∏i : Fin n,(z-lambdaVector n lambda memory i) := by
  rw [NLAPolynomialInterpolationAlgebra.pointProduct_eq]
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,lambdaVector]
  exact Finset.prod_range (fun i=>z-readComplex memory lambda i)

theorem pencilValue_eq_charpoly (n k lambda K L R node : ℕ) (memory : ℕ→ℝ)
    (hNorm : ∀i,i < n → ‖readComplex memory lambda i‖≤2) :
    NLAFFTClientReferenceCauchyPencilValuesData.pencilValue n k lambda K L R node memory=
      (representedMatrix n k lambda K L R memory).charpoly.eval
        (NLAScalarCauchyExternalNodes.point (samples n) node) := by
  have hAway : ∀i : Fin n,NLAScalarCauchyExternalNodes.point (samples n) node≠
      lambdaVector n lambda memory i := by
    intro i
    exact NLAScalarCauchyExternalNodes.point_away _ _ _ (hNorm i.val i.isLt)
  have he:=charpoly_eval_low_rank n k (lambdaVector n lambda memory)
    (smallMatrix k K memory) (leftMatrix n k L memory) (rightMatrix n k R memory)
    (NLAScalarCauchyExternalNodes.point (samples n) node) hAway
  have hMat : (fun row col : Fin k=>(if row.val=col.val then (1:ℂ) else 0)-
      ksValue n k lambda K L R row.val col.val node memory)=
    1-(smallMatrix k K memory*leftMatrix n k L memory)*
      Matrix.diagonal (fun i=>(NLAScalarCauchyExternalNodes.point (samples n) node-
        lambdaVector n lambda memory i)⁻¹)*rightMatrix n k R memory := by
    funext row col
    change (if row.val=col.val then (1:ℂ) else 0)-_ =
      (if row=col then (1:ℂ) else 0)-_
    rw [ks_entry]
    congr 1
    simp only [Fin.ext_iff]
  unfold NLAFFTClientReferenceCauchyPencilValuesData.pencilValue representedMatrix
  rw [hMat,pointProduct_eval,he]
  exact mul_comm _ _

theorem represented_degree (n k lambda K L R : ℕ) (memory : ℕ→ℝ) :
    (representedMatrix n k lambda K L R memory).charpoly.degree < (samples n : WithBot ℕ) := by
  rw [Matrix.charpoly_degree_eq_dim,Fintype.card_fin]
  unfold samples
  exact_mod_cast Nat.lt_succ_self n

theorem interpolant_eq_charpoly (n k lambda K L R : ℕ) (memory : ℕ→ℝ)
    (hNorm : ∀i,i < n → ‖readComplex memory lambda i‖≤2) :
    NLAPolynomialInterpolationAlgebra.interpolant (samples n)
      (NLAScalarCauchyExternalNodes.point (samples n))
      (fun j=>NLAFFTClientReferenceCauchyPencilValuesData.pencilValue n k lambda K L R j memory)=
        (representedMatrix n k lambda K L R memory).charpoly := by
  apply Eq.symm
  apply NLAPolynomialInterpolationAlgebra.interpolant_unique
    (samples n) (NLAScalarCauchyExternalNodes.point (samples n))
    (fun j=>NLAFFTClientReferenceCauchyPencilValuesData.pencilValue n k lambda K L R j memory)
    (NLAScalarCauchyExternalNodes.range_injective (samples n))
    (representedMatrix n k lambda K L R memory).charpoly
    (represented_degree n k lambda K L R memory)
  intro j hj
  exact (pencilValue_eq_charpoly n k lambda K L R j memory hNorm).symm

end NLAFFTClientReferenceCauchyPencilCharpolyValues
