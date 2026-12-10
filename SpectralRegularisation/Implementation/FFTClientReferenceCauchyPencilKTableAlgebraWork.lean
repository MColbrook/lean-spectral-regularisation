module

/- Attributed higher-client port of ReferenceCauchyPencilKTableAlgebraWork; original guarded
source SHA256 63d895e377c32526f12ef47fe3f39d66c882b4875c94c25b1b4c2fea57979940. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKTableProductWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilLeftActionAlgebraWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilKTableAlgebra
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientReferenceCauchyPencilKTableProduct NLAOrdinaryRectangularProductWords

def ksValue (n k lambda K L R row column node : ℕ) (memory : ℕ→ℝ) : ℂ :=
  ∑ a ∈ Finset.range k,readComplex memory K (row*k+a)*
    NLAFFTClientReferenceCauchyPencilTableInvariant.value n k lambda L R a column node memory

theorem value_after_product (radix n k lambda K L R B row column node : ℕ)
    (initial product : MachineState)
    (h : ProductOutput radix n k lambda K L R B initial product)
    (hr : row < k) (hc : column < k)
    (hLambda : lambda+2*n≤B) (hR : R+2*n*k≤B) :
    NLAFFTClientReferenceCauchyPencilTableInvariant.value n k lambda B R row column node product.memory=
      ksValue n k lambda K L R row column node initial.memory := by
  have hPrefix : ∀x, x < B → product.memory x=initial.memory x :=
    fun x hx=>h.memory x (Or.inl hx)
  have hLambdaWord : ∀i, i < n →
      readComplex product.memory lambda i=readComplex initial.memory lambda i := by
    intro i hi
    exact read_prefix _ _ B _ _ hPrefix (by omega)
  have hRightWord : ∀i, i < n →
      readComplex product.memory R (i*k+column)=
        readComplex initial.memory R (i*k+column) := by
    intro i hi
    exact read_prefix _ _ B _ _ hPrefix
      (le_trans (right_end R k n i column hi hc) hR)
  have hSum :
      NLAFFTClientReferenceCauchyPencilTableInvariant.value n k lambda B R row column node product.memory=
      NLAScalarCauchyNumeratorAlgebra.cauchySum n (readComplex initial.memory lambda)
        (fun i=>NLAFFTClientReferenceCauchyPencilLeftActionAlgebra.leftAction n k row i
          (readComplex initial.memory K) (readComplex initial.memory L))
        (fun i=>readComplex initial.memory R (i*k+column))
        (NLAScalarCauchyExternalNodes.point (NLAReferenceCauchyPencilLayout.samples n) node) := by
    unfold NLAFFTClientReferenceCauchyPencilTableInvariant.value
      NLAScalarCauchyNumeratorAlgebra.cauchySum
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    have hin:=Finset.mem_range.mp hi
    rw [hLambdaWord i hin,hRightWord i hin,h.entries row hr i hin]
    rfl
  rw [hSum]
  simpa only [ksValue,NLAFFTClientReferenceCauchyPencilLeftActionAlgebra.entry,
    NLAFFTClientReferenceCauchyPencilTableInvariant.value] using
    NLAFFTClientReferenceCauchyPencilLeftActionAlgebra.cauchy_left_action n k row column
      (readComplex initial.memory lambda) (readComplex initial.memory K)
      (readComplex initial.memory L) (readComplex initial.memory R)
      (NLAScalarCauchyExternalNodes.point (NLAReferenceCauchyPencilLayout.samples n) node)

end NLAFFTClientReferenceCauchyPencilKTableAlgebra
