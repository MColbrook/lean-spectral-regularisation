module

public import SpectralRegularisation.Implementation.ExternalUniformMatrixBackendWork
public import SpectralRegularisation.Implementation.RootManuscriptContractWork

@[expose] public section

/-! Word-level decoder bridges and the exact semantic postcondition for final
spectral assembly. The word premises are discharged by the actual copying,
subtraction and backend stages. The final theorem here is an assembly lemma;
the norm, simplicity and kappa/gap estimates are explicit obligations of the
spectral construction and are not claimed to follow from invertibility alone.
-/
noncomputable section
set_option autoImplicit false
namespace NLARootFinalAssemblyViews
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
open scoped Matrix.Norms.L2Operator

theorem readMatrix_of_words (n source output : ℕ) (initial final : ℕ → ℝ)
    (hWords : ∀ j < 2*n*n, final (output+j) = initial (source+j)) :
    readMatrix final output n = readMatrix initial source n := by
  ext r c
  have hk := rowMajor_lt n r.val c.val r.isLt c.isLt
  have hReal : 2*(n*r.val+c.val) < 2*n*n := by
    simp only [Nat.mul_assoc]
    omega
  have hImag : 2*(n*r.val+c.val)+1 < 2*n*n := by
    simp only [Nat.mul_assoc]
    omega
  change Complex.mk (final (output+2*(n*r.val+c.val)))
      (final (output+2*(n*r.val+c.val)+1)) =
    Complex.mk (initial (source+2*(n*r.val+c.val)))
      (initial (source+2*(n*r.val+c.val)+1))
  apply Complex.ext
  · exact hWords _ hReal
  · simpa only [Nat.add_assoc] using hWords _ hImag

theorem readMatrix_below_frame (n base limit : ℕ) (initial final : ℕ → ℝ)
    (hEnd : base+2*n*n ≤ limit) (hFrame : ∀ k < limit, final k = initial k) :
    readMatrix final base n = readMatrix initial base n := by
  apply readMatrix_of_words
  intro j hj
  apply hFrame
  omega

theorem readVector_of_words (n source output : ℕ) (initial final : ℕ → ℝ)
    (hWords : ∀ j < 2*n, final (output+j) = initial (source+j)) :
    (fun i : Fin n => readComplex final output i.val) =
      (fun i : Fin n => readComplex initial source i.val) := by
  funext i
  have hReal : 2*i.val < 2*n := by omega
  have hImag : 2*i.val+1 < 2*n := by omega
  apply Complex.ext
  · change final (output+2*i.val) = initial (source+2*i.val)
    exact hWords _ hReal
  · change final (output+2*i.val+1) = initial (source+2*i.val+1)
    simpa only [Nat.add_assoc] using hWords _ hImag

theorem readVector_below_frame (n base limit : ℕ) (initial final : ℕ → ℝ)
    (hEnd : base+2*n ≤ limit) (hFrame : ∀ k < limit, final k = initial k) :
    (fun i : Fin n => readComplex final base i.val) =
      (fun i : Fin n => readComplex initial base i.val) := by
  apply readVector_of_words
  intro j hj
  apply hFrame
  omega

theorem readMatrix_of_subtracted_words (n left right output : ℕ)
    (initial final : ℕ → ℝ)
    (hWords : ∀ j < 2*n*n,
      final (output+j) = initial (left+j)-initial (right+j)) :
    readMatrix final output n = readMatrix initial left n-readMatrix initial right n := by
  ext r c
  have hk := rowMajor_lt n r.val c.val r.isLt c.isLt
  have hReal : 2*(n*r.val+c.val) < 2*n*n := by
    simp only [Nat.mul_assoc]
    omega
  have hImag : 2*(n*r.val+c.val)+1 < 2*n*n := by
    simp only [Nat.mul_assoc]
    omega
  apply Complex.ext
  · change final (output+2*(n*r.val+c.val)) =
      initial (left+2*(n*r.val+c.val))-initial (right+2*(n*r.val+c.val))
    exact hWords _ hReal
  · change final (output+2*(n*r.val+c.val)+1) =
      initial (left+2*(n*r.val+c.val)+1)-initial (right+2*(n*r.val+c.val)+1)
    simpa only [Nat.add_assoc] using hWords _ hImag

theorem decode_perturbation (n : ℕ) (m : ℕ → ℝ) :
    (decodeOutput n m).perturbation = readMatrix m 0 n := by
  ext r c <;> simp [decodeOutput,readComplex,readMatrix,NLAMatrixBlockGather.complexWord,Nat.mul_comm]

theorem decode_eigenvalues (n : ℕ) (m : ℕ → ℝ) :
    (decodeOutput n m).eigenvalues = fun i => readComplex m (2*n*n) i.val := by rfl

theorem decode_eigenbasis (n : ℕ) (m : ℕ → ℝ) :
    (decodeOutput n m).eigenbasis = readMatrix m (2*n*n+2*n) n := by
  ext r c <;> simp [decodeOutput,readComplex,readMatrix,NLAMatrixBlockGather.complexWord,Nat.mul_comm]

theorem decode_inverse (n : ℕ) (m : ℕ → ℝ) :
    (decodeOutput n m).inverseEigenbasis = readMatrix m (4*n*n+2*n) n := by
  ext r c <;> simp [decodeOutput,readComplex,readMatrix,NLAMatrixBlockGather.complexWord,Nat.mul_comm]

theorem reconstructed_diagonalises {n : ℕ} (X W : CMatrix n) (v : Fin n → ℂ)
    (hWX : W*X = 1) :
    (X*Matrix.diagonal v*W)*X = X*Matrix.diagonal v := by
  rw [Matrix.mul_assoc, hWX, Matrix.mul_one]

theorem correctOutput_of_fields {n : ℕ} (A X W : CMatrix n) (v : Fin n → ℂ)
    (delta C : ℝ) (m : ℕ → ℝ)
    (hE : (decodeOutput n m).perturbation = X*Matrix.diagonal v*W-A)
    (hV : (decodeOutput n m).eigenvalues = v)
    (hX : (decodeOutput n m).eigenbasis = X)
    (hW : (decodeOutput n m).inverseEigenbasis = W)
    (hRadius : ‖X*Matrix.diagonal v*W-A‖ < delta)
    (hSimple : Function.Injective v) (hXW : X*W = 1) (hWX : W*X = 1)
    (hGap : 0 < spectralGap (X*Matrix.diagonal v*W))
    (hRatio : eigenbasisConditionNumber (X*Matrix.diagonal v*W) /
      spectralGap (X*Matrix.diagonal v*W) ≤ C*Real.rpow ((n:ℝ)/delta) (20/3:ℝ)) :
    CorrectOutput A delta C (decodeOutput n m) := by
  have hReconstruction : A+(X*Matrix.diagonal v*W-A) = X*Matrix.diagonal v*W := by abel
  unfold CorrectOutput
  rw [hE,hV,hX,hW,hReconstruction]
  exact ⟨hRadius,hSimple,hXW,hWX,rfl,hGap,hRatio⟩

end NLARootFinalAssemblyViews
end
