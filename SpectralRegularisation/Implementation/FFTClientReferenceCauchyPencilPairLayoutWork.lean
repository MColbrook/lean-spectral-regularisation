module

/- Attributed higher-client port of ReferenceCauchyPencilPairLayoutWork; original guarded
source SHA256 5c97b2e76d13910f2b33af201c0e67a42d5748a9e9ce4df809e46812538b1717. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilPairCharpolyCopyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilPairLayout
open NLAFFTClientReferenceCauchyPencilPairProgram NLAFFTClientReferenceCauchyPencilPairCharpolyCopy
open NLAReferenceCauchyPencilAugmentationData

theorem base_ge (n k A : ℕ) : A ≤ coefficientBase n k A := by
  rcases layout_order n k A with ⟨a,b,c,d,e⟩
  exact a.trans (b.trans (c.trans (d.trans e)))

theorem aug_K_end (k A : ℕ) : kBase k A+2*(k+1)*(k+1)=lBase k A := by
  unfold lBase kBottom kBase
  ring
theorem aug_L_end (n k A : ℕ) : lBase k A+2*(k+1)*n=rBase n k A := by
  unfold rBase
  ring
theorem aug_R_end (n k A : ℕ) : rBase n k A+2*n*(k+1)=coefficientBase n k A := by
  unfold coefficientBase endAddress
  ring

theorem augmented_sources (n k A : ℕ) :
    kBase k A+2*(k+1)*(k+1) ≤ coefficientBase n k A ∧
      lBase k A+2*(k+1)*n ≤ coefficientBase n k A ∧
      rBase n k A+2*n*(k+1) ≤ coefficientBase n k A := by
  rcases layout_order n k A with ⟨a,b,c,d,e⟩
  rw [aug_K_end,aug_L_end,aug_R_end]
  exact ⟨d.trans e,e,le_rfl⟩

theorem live_layout (n B : ℕ) :
    B ≤ p1Base n B ∧ B+2*(n+1)=p1Base n B ∧
      p1Base n B+2*(n+1)=qBase n B ∧ qBase n B+2*(n+1)=scratch n B ∧
      p1Base n B ≤ scratch n B ∧ qBase n B ≤ scratch n B := by
  unfold p1Base qBase scratch
  omega

theorem scratch_ge_base (n B : ℕ) : B ≤ scratch n B := by unfold scratch;omega
theorem first_end_le (radix n k B : ℕ) :
    NLAFFTClientReferenceCauchyPencilInterpolationData.scratchEnd radix n k (scratch n B) ≤ scratchEnd radix n k B :=
  le_max_left _ _
theorem second_end_le (radix n k B : ℕ) :
    NLAFFTClientReferenceCauchyPencilInterpolationData.scratchEnd radix n (k+1) (scratch n B) ≤ scratchEnd radix n k B :=
  le_max_right _ _
theorem end_ge_scratch (radix n k B : ℕ) : scratch n B ≤ scratchEnd radix n k B :=
  (scratch_ge radix n k (scratch n B)).trans (first_end_le radix n k B)

end NLAFFTClientReferenceCauchyPencilPairLayout
