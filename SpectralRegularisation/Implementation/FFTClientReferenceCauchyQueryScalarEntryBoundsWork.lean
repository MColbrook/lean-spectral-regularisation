module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryScalarEntryBoundsWork; original source SHA256
6abd3c66e3b4fadaa75d3d558d94b38a51dd4cbdeeeabe65ec6b36fbf90ba458. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryScalarEntryRoundTripWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryScalarEntry
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientReferenceCauchyQueryLayout

theorem complex_low_frame (initial memory : ℕ→ℝ) (base index cutoff : ℕ)
    (h : ∀ x,x<cutoff → memory x=initial x) (hEnd : base+2*(index+1)≤cutoff) :
    readComplex memory base index=readComplex initial base index := by
  apply Complex.ext <;> simp only [readComplex]
  · exact h _ (by omega)
  · exact h _ (by omega)

theorem complex_high_frame (initial memory : ℕ→ℝ) (base index cutoff : ℕ)
    (h : ∀ x,cutoff≤x → memory x=initial x) (hBase : cutoff≤base) :
    readComplex memory base index=readComplex initial base index := by
  apply Complex.ext <;> simp only [readComplex]
  · exact h _ (by omega)
  · exact h _ (by omega)

theorem multipoint_output_lower (radix n B : ℕ) : B≤NLAFFTClientMultipointAllocationResult.outputBase radix n B := by
  unfold NLAFFTClientMultipointAllocationResult.outputBase NLAFFTClientPolynomialMultipointLayout.remainderBase
    NLAFFTClientPolynomialMultipointLayout.treeEnd NLAPolynomialProductTreeLayout.levelBase
  omega

theorem multipoint_arena_lower (radix N n B : ℕ) : B≤NLAFFTClientMultipointAllocationResult.arenaEnd radix N n B := by
  unfold NLAFFTClientMultipointAllocationResult.arenaEnd NLAFFTClientMultipointAllocationResult.compactFront
    NLAFFTClientPolynomialMultipointLayout.workspaceEnd NLAFFTClientPolynomialMultipointLayout.workspace
    NLAFFTClientPolynomialMultipointLayout.remainderBase NLAFFTClientPolynomialMultipointLayout.treeEnd
    NLAPolynomialProductTreeLayout.levelBase
  omega

theorem scalar_node_lower (radix n B : ℕ) : B≤NLAFFTClientScalarCauchyQueryData.firstArena radix n B :=
  NLAFFTClientScalarCauchyQueryData.firstArena_ge radix n B

theorem denominator_above_dead_buffer (radix n r B : ℕ) :
    B+2*r≤NLAFFTClientScalarCauchyQueryData.denominatorValuesBase radix n r B := by
  have ha:=scalar_node_lower radix n B
  have hb:=multipoint_output_lower radix r (NLAFFTClientScalarCauchyQueryData.firstArena radix n B)
  have hc:=NLAFFTClientScalarCauchyQuerySecond.values_span radix (NLAFFTClientScalarCauchyQueryData.capacity n) r
    (NLAFFTClientScalarCauchyQueryData.firstArena radix n B)
  have hd:=multipoint_output_lower radix r (NLAFFTClientScalarCauchyQueryData.firstEnd radix n r B)
  change _≤NLAFFTClientScalarCauchyQueryData.firstEnd radix n r B at hc
  change NLAFFTClientScalarCauchyQueryData.firstEnd radix n r B≤
    NLAFFTClientScalarCauchyQueryData.denominatorValuesBase radix n r B at hd
  omega

theorem cauchySum_congr (n : ℕ) (p a b q c d : ℕ→ℂ) (z : ℂ)
    (hp : ∀ i,i<n → p i=q i) (ha : ∀ i,i<n → a i=c i) (hb : ∀ i,i<n → b i=d i) :
    NLAScalarCauchyNumeratorAlgebra.cauchySum n p a b z=
      NLAScalarCauchyNumeratorAlgebra.cauchySum n q c d z := by
  unfold NLAScalarCauchyNumeratorAlgebra.cauchySum
  apply Finset.sum_congr rfl
  intro i hi
  rw [hp i (Finset.mem_range.mp hi),ha i (Finset.mem_range.mp hi),hb i (Finset.mem_range.mp hi)]

theorem pointProduct_congr (n : ℕ) (p q : ℕ→ℂ) (h : ∀ i,i<n → p i=q i) :
    NLAPolynomialInterpolationAlgebra.pointProduct n p=NLAPolynomialInterpolationAlgebra.pointProduct n q := by
  rw [NLAPolynomialInterpolationAlgebra.pointProduct_eq,NLAPolynomialInterpolationAlgebra.pointProduct_eq]
  apply Finset.prod_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem right_index_end (n k r column i right B : ℕ) (hi : i<n) (hc : column<k)
    (hBefore : right+2*n*k≤B) : right+2*(i*k+column+1)≤B := by
  have hh:=Nat.mul_le_mul_right k (show i+1≤n by omega)
  nlinarith only [hh,hc,hBefore]

end NLAFFTClientReferenceCauchyQueryScalarEntry
