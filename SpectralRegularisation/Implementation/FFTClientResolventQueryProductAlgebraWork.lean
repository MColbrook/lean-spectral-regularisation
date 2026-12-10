module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryProductAlgebraWork; original source SHA256
e7f9666b4d3e2412951b629adf49fa4c9ac5f0bb87d80ee5faff8317116c754f. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryProductProductWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryTableInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryProductAlgebra
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientResolventQueryProductProgram NLAFFTClientResolventQueryProductProduct
open NLAGeneralRectangularProductWords

def interactionValue (n rightWidth lambda left right row column : ℕ)
    (z : ℂ) (memory : ℕ→ℝ) : ℂ :=
  NLAScalarCauchyNumeratorAlgebra.cauchySum n (readComplex memory lambda)
    (fun i=>readComplex memory left (row*n+i))
    (fun i=>readComplex memory right (i*rightWidth+column)) z

def productValue (onLeft : Bool)
    (n k p queries lambda K L R row column node : ℕ) (memory : ℕ→ℝ) : ℂ :=
  NLAScalarCauchyNumeratorAlgebra.cauchySum n (readComplex memory lambda)
    (fun i=>if onLeft then entryValue memory n p K L row i
      else readComplex memory R (row*n+i))
    (fun i=>if onLeft then readComplex memory R (i*k+column)
      else entryValue memory k p K L i column)
    (readComplex memory queries node)

def pencilValue (onLeft : Bool)
    (n k p queries lambda K L R row column node : ℕ) (memory : ℕ→ℝ) : ℂ :=
  if onLeft then
    ∑a∈Finset.range p,readComplex memory K (row*p+a)*
      interactionValue n k lambda L R a column (readComplex memory queries node) memory
  else
    ∑a∈Finset.range p,
      interactionValue n p lambda R K row a (readComplex memory queries node) memory*
        readComplex memory L (a*k+column)

theorem productValue_eq_pencilValue (onLeft : Bool)
    (n k p queries lambda K L R row column node : ℕ) (memory : ℕ→ℝ) :
    productValue onLeft n k p queries lambda K L R row column node memory=
      pencilValue onLeft n k p queries lambda K L R row column node memory := by
  cases onLeft <;>
    simp only [productValue,pencilValue,interactionValue,entryValue,
      NLAScalarCauchyNumeratorAlgebra.cauchySum,Bool.false_eq_true,↓reduceIte]
  all_goals
    simp_rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro i hi
    ring

theorem value_after_product (onLeft : Bool)
    (radix n k p count queries lambda K L R B row column node : ℕ)
    (initial product : MachineState)
    (h : ProductOutput onLeft radix n k p count queries lambda K L R B initial product)
    (hr : row<k) (hc : column<k) (hj : node<count)
    (hLambda : lambda+2*n≤ B) (hR : R+2*n*k≤ B)
    (hQueries : queries+2*count≤ B) :
    NLAFFTClientReferenceCauchyQueryTableInvariant.value n k count queries lambda
      (if onLeft then B else R) (if onLeft then R else B)
      row column node product.memory=
        productValue onLeft n k p queries lambda K L R row column node initial.memory := by
  have hPrefix : ∀x,x<B → product.memory x=initial.memory x :=
    fun x hx=>h.memory x (Or.inl hx)
  have hLambdaWord : ∀i,i<n →
      readComplex product.memory lambda i=readComplex initial.memory lambda i := by
    intro i hi
    exact read_prefix _ _ B _ _ hPrefix (by omega)
  have hQueryWord : readComplex product.memory queries node=
      readComplex initial.memory queries node :=
    read_prefix _ _ B _ _ hPrefix (by omega)
  cases onLeft with
  | false =>
    have hLeftWord : ∀i,i<n →
        readComplex product.memory R (row*n+i)=
          readComplex initial.memory R (row*n+i) := by
      intro i hi
      exact read_prefix _ _ B _ _ hPrefix
        (le_trans (right_end R n k row i hr hi) (by nlinarith))
    dsimp only [NLAFFTClientReferenceCauchyQueryTableInvariant.value,productValue]
    simp only [Bool.false_eq_true,↓reduceIte]
    unfold NLAScalarCauchyNumeratorAlgebra.cauchySum
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    have hin:=Finset.mem_range.mp hi
    rw [hLambdaWord i hin,hQueryWord,hLeftWord i hin]
    have he:=h.entries i (by simpa [productRows] using hin)
      column (by simpa [productCols] using hc)
    have he' : readComplex product.memory B (i*k+column)=
        entryValue initial.memory k p K L i column := by simpa [productCols] using he
    rw [he']
  | true =>
    have hRightWord : ∀i,i<n →
        readComplex product.memory R (i*k+column)=
          readComplex initial.memory R (i*k+column) := by
      intro i hi
      exact read_prefix _ _ B _ _ hPrefix
        (le_trans (right_end R k n i column hi hc) hR)
    dsimp only [NLAFFTClientReferenceCauchyQueryTableInvariant.value,productValue]
    simp only [Bool.false_eq_true,↓reduceIte]
    unfold NLAScalarCauchyNumeratorAlgebra.cauchySum
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    have hin:=Finset.mem_range.mp hi
    rw [hLambdaWord i hin,hQueryWord,hRightWord i hin]
    have he:=h.entries row (by simpa [productRows] using hr)
      i (by simpa [productCols] using hin)
    have he' : readComplex product.memory B (row*n+i)=
        entryValue initial.memory n p K L row i := by simpa [productCols] using he
    rw [he']

theorem value_after_product_pencil (onLeft : Bool)
    (radix n k p count queries lambda K L R B row column node : ℕ)
    (initial product : MachineState)
    (h : ProductOutput onLeft radix n k p count queries lambda K L R B initial product)
    (hr : row<k) (hc : column<k) (hj : node<count)
    (hLambda : lambda+2*n≤ B) (hR : R+2*n*k≤ B)
    (hQueries : queries+2*count≤ B) :
    NLAFFTClientReferenceCauchyQueryTableInvariant.value n k count queries lambda
      (if onLeft then B else R) (if onLeft then R else B)
      row column node product.memory=
        pencilValue onLeft n k p queries lambda K L R row column node initial.memory :=
  (value_after_product onLeft radix n k p count queries lambda K L R B row column node
    initial product h hr hc hj hLambda hR hQueries).trans
      (productValue_eq_pencilValue onLeft n k p queries lambda K L R row column node
        initial.memory)

end NLAFFTClientResolventQueryProductAlgebra
