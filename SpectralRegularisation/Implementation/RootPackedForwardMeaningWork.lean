module

public import SpectralRegularisation.Implementation.QuotientPolynomialPackingSemanticWork
public import SpectralRegularisation.Implementation.QuotientFFTRootWork
public import SpectralRegularisation.Implementation.RootQuotientProductCodecWork
public import SpectralRegularisation.Implementation.QuotientProductBFSShapeWork

@[expose] public section

/-! Meaning of physically packed and transformed coefficient arrays.
All premises are frozen finite result records and coefficient equalities.
This bridge executes no packing, transform or copy, and proves no clock. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPackedForwardMeaning
open scoped BigOperators
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientFFTCoefficientCodec NLAQuotientFFTPrincipalRoot
open NLAQuotientFFTBlockPacking NLAQuotientFFTOrthogonality
open NLAQuotientFFTInvariant NLAQuotientProductBFSShape
open NLARootQuotientProductBridge

def paddedClasses (m b source : ℕ) (memory : ℕ → ℝ) :
    ℕ → AdjoinRoot (modulus ℂ (2*b)) := fun row =>
  if row<m then AdjoinRoot.mk (modulus ℂ (2*b))
    (blockPolynomial b (readComplex memory source) row) else 0

theorem packing_coefficient_classes (m b source canonical : ℕ)
    (initial packed : MachineState)
    (hPack : NLAQuotientPolynomialPackingRoot.Result m b source canonical initial packed)
    (row : ℕ) (hr : row < 2*m) :
    coefficientClasses (2*b) canonical packed.memory row
      =paddedClasses m b source initial.memory row := by
  simpa [coefficientClasses,paddedClasses] using
    NLAQuotientPolynomialPackingSemantic.packed_class m b source canonical initial packed hPack row hr

theorem packed_forward (m b ell step source canonical fftArena targetBase : ℕ)
    (hL : 2^ell=2*m) (initial packed fftInitial fft target : MachineState)
    (hPack : NLAQuotientPolynomialPackingRoot.Result m b source canonical initial packed)
    (hFFT : NLAQuotientFFTRoot.Result ell (2*b) step canonical fftArena fftInitial fft)
    (hInputMemory : fftInitial.memory=packed.memory)
    (hCopy : ∀ row, row < 2*m → ∀ i, i < 2*b →
      readComplex target.memory targetBase (row*(2*b)+i)
        =readComplex fft.memory (fft.indices 15) (row*(2*b)+i))
    (row : ℕ) (hr : row < 2*m) :
    encoded (2*b) (fun i => readComplex target.memory targetBase (row*(2*b)+i))
      =transform (2*m) ((quotientRoot ℂ (2*b))^step)
        (paddedClasses m b source initial.memory) row := by
  have hval := hFFT.values row (by simpa [hL] using hr)
  rw [hL,hInputMemory] at hval
  calc
    _ = encoded (2*b) (fun i => readComplex fft.memory (fft.indices 15) (row*(2*b)+i)) :=
      encoded_prefix_ext _ _ _ (hCopy row hr)
    _ = transform (2*m) ((quotientRoot ℂ (2*b))^step)
        (coefficientClasses (2*b) canonical packed.memory) row := hval
    _ = transform (2*m) ((quotientRoot ℂ (2*b))^step)
        (paddedClasses m b source initial.memory) row := by
      unfold transform
      apply Finset.sum_congr rfl
      intro i hi
      rw [packing_coefficient_classes m b source canonical initial packed hPack
        i (Finset.mem_range.mp hi)]

theorem shaped_packed_forward (h source canonical fftArena targetBase : ℕ)
    (initial packed fftInitial fft target : MachineState)
    (hPack : NLAQuotientPolynomialPackingRoot.Result (blockCount h) (blockWidth h)
      source canonical initial packed)
    (hFFT : NLAQuotientFFTRoot.Result (h/2+1) (coefficientDim h) (runtimeStep h)
      canonical fftArena fftInitial fft)
    (hInputMemory : fftInitial.memory=packed.memory)
    (hCopy : ∀ row, row < transformLength h → ∀ i, i < coefficientDim h →
      readComplex target.memory targetBase (row*(coefficientDim h)+i)
        =readComplex fft.memory (fft.indices 15) (row*(coefficientDim h)+i))
    (row : ℕ) (hr : row < transformLength h) :
    encoded (coefficientDim h) (fun i =>
      readComplex target.memory targetBase (row*(coefficientDim h)+i))
      =transform (transformLength h) ((quotientRoot ℂ (coefficientDim h))^(runtimeStep h))
        (fun q => if q < blockCount h then
          AdjoinRoot.mk (modulus ℂ (coefficientDim h))
            (blockPolynomial (blockWidth h) (readComplex initial.memory source) q)
          else 0) row := by
  have hL : 2^(h/2+1)=2*(blockCount h) := by
    simpa [transformLength] using (transformLength_eq h).symm
  have ht := packed_forward (blockCount h) (blockWidth h) (h/2+1) (runtimeStep h)
    source canonical fftArena targetBase hL initial packed fftInitial fft target
    hPack hFFT hInputMemory hCopy row hr
  calc
    _ = transform (transformLength h) ((quotientRoot ℂ (coefficientDim h))^(runtimeStep h))
        (paddedClasses (blockCount h) (blockWidth h) source initial.memory) row := ht
    _ = _ := by
      unfold transform
      apply Finset.sum_congr rfl
      intro q hq
      congr 1

end NLARootPackedForwardMeaning
end
