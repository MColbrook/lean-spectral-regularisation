module

public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimeDirectionsMeaningWork

@[expose] public section

/-! Actual stored Bnew is exactly Bold+K*(Xq)*(q-transpose*Y). Every
operand below is linked to the current retained words of the actual fixed
runtime. Original source spans are the only additional memory conditions. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialRuntimeMatrixMeaning
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAMatrixMemoryRefinement Matrix
  NLARootOldPoleInitialRuntimeState NLARootOldPoleInitialRuntimePipeline
  NLARootOldPoleInitialRuntimeFrames NLARootOldPoleInitialRuntimeWords
  NLARootOldPoleInitialRuntimeDirectionsMeaning
open scoped Matrix

variable {q R : ℕ} {initial saved scalar flat core direction outer updated : MachineState}

theorem outer_matrix (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    readMatrix outer.memory (outer.indices 106200) (initial.indices 0)=Matrix.of (fun i j=>
      NLAIndividualMatrixVector.readVector (initial.indices 0) updated.memory (updated.indices 91094) i *
      NLAIndividualMatrixVector.readVector (initial.indices 0) updated.memory (updated.indices 91095) j) := by
  have hw:=h.outer_result.words
  dsimp only at hw
  rw [h.direction_dimension] at hw
  have hm:readMatrix outer.memory (outer.indices 106200) (initial.indices 0)=Matrix.of (fun i j=>
      NLAIndividualMatrixVector.readVector (initial.indices 0) direction.memory (direction.indices 91094) i *
      NLAIndividualMatrixVector.readVector (initial.indices 0) direction.memory (direction.indices 91095) j):=by
    ext i j
    simpa only [readMatrix,NLAIndividualMatrixVector.readVector,NLAPolynomialDegree.readComplex,
      NLAMatrixBlockGather.complexWord,Matrix.of_apply,Nat.mul_comm] using hw i j
  rw [←(retained_direction_vectors h).1,←(retained_direction_vectors h).2] at hm
  exact hm

theorem matrix_meaning (h : Pipeline q R initial saved scalar flat core direction outer updated)
    (hX : initial.indices 91088+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hY : initial.indices 91089+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hB : initial.indices 91086+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    readMatrix updated.memory (updated.indices 106400) (initial.indices 0)=
      readMatrix initial.memory (initial.indices 91086) (initial.indices 0)+
        (updated.registers 106165:ℂ) • Matrix.of (fun i j=>
          (readMatrix initial.memory (initial.indices 91088) (initial.indices 0) *ᵥ
            NLAIndividualMatrixVector.readVector (initial.indices 0) updated.memory (updated.indices 91092)) i *
          (NLAIndividualMatrixVector.readVector (initial.indices 0) updated.memory (updated.indices 91092) ᵥ*
            readMatrix initial.memory (initial.indices 91089) (initial.indices 0)) j) := by
  have hBPointer:outer.indices 91086=initial.indices 91086:=
    (h.update_result.indices 91086 (by decide) (by left;decide)).symm.trans
      ((external_frame h).indices 91086 (by unfold NLARootOldPoleInitialRuntimeState.StableIndex;decide))
  have hBMeaning:readMatrix outer.memory (outer.indices 91086) (initial.indices 0)=
      readMatrix initial.memory (initial.indices 91086) (initial.indices 0):=by
    rw [hBPointer]
    exact NLASeedEigenvectorDirectMeaning.matrix_prefix _ _ _ initial.memory outer.memory hB (outer_prefix_initial h)
  have hm:=h.update_result.matrix
  dsimp only at hm
  rw [h.outer_dimension] at hm
  rw [hBMeaning,outer_matrix h,←h.update_result.reals 106165 (by decide)] at hm
  rcases direction_products h hX hY with ⟨hu,hr⟩
  rw [hu,hr] at hm
  exact hm

end NLARootOldPoleInitialRuntimeMatrixMeaning
end
