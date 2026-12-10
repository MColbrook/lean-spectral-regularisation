module

public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimeOutputViewsWork
public import SpectralRegularisation.Implementation.RootOldPoleInitialSourceWork

@[expose] public section

/-! Connect the actual runtime words to the mathematical initial reference.
All scalars, flat vectors and Bnew are read from the actual final state;
the existing Result is an internally produced stage certificate in the
later whole-program caller, never an additional Main hypothesis. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleRuntimeMeaning
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLAPolynomialDegree
  NLARootOldPoleInitialRuntime NLARootOldPoleInitialGeometry
  NLARootOldPoleInitialSource NLARootOldPoleReferenceDistance
  NLARootOldPoleFrobenius NLARootOldPoleFlatAlgebra NLARootOldPoleOneColumn
  Matrix WithLp
open scoped Matrix.Norms.L2Operator

theorem sigma_value {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    final.registers 106134=updateScale (initial.indices 0) (initial.indices 91010)
      (initial.registers 90000) (initial.registers 106180) := by
  rw [h.sigma,h.radius,h.eta,h.lower_bound]
  rfl

theorem core_value {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    final.registers 106165=initialCore
      (readMatrix initial.memory (initial.indices 91088) (initial.indices 0))
      (readMatrix initial.memory (initial.indices 91089) (initial.indices 0))
      (initial.indices 91010) (initial.registers 90000) (initial.registers 106180)
      (final.registers 106150) := by
  rw [h.core,sigma_value h,h.alpha,h.beta]
  rfl

theorem flat_vector_eq (initial final : MachineState) :
    flatVector initial final=toLp 2 (NLAIndividualMatrixVector.readVector
      (initial.indices 0) final.memory (final.indices 17)) := by
  ext i
  change NLAPolynomialDegree.readComplex final.memory (final.indices 17) (1*i.val)=
    NLAPolynomialDegree.readComplex final.memory (final.indices 17) i.val
  rw [one_mul]

theorem matrix_value {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    readMatrix final.memory (final.indices 21) (initial.indices 0)=initialMatrix
      (readMatrix initial.memory (initial.indices 91086) (initial.indices 0))
      (readMatrix initial.memory (initial.indices 91088) (initial.indices 0))
      (readMatrix initial.memory (initial.indices 91089) (initial.indices 0))
      (initial.indices 91010) (initial.registers 90000) (initial.registers 106180) := by
  let X:=readMatrix initial.memory (initial.indices 91088) (initial.indices 0)
  let Y:=readMatrix initial.memory (initial.indices 91089) (initial.indices 0)
  let v:=NLAIndividualMatrixVector.readVector (initial.indices 0) final.memory (final.indices 17)
  let c:=final.registers 106150
  let sigma:=updateScale (initial.indices 0) (initial.indices 91010)
    (initial.registers 90000) (initial.registers 106180)
  have hv (i : Fin (initial.indices 0)) : v i=(1:ℂ)/(c:ℂ) := h.flat_words i
  have hFlat:=flat_core_update X Y v c (fieldScale X) (fieldScale Y) sigma
    (ne_of_gt h.scale_positive) hv
  have hK:=core_value h
  dsimp only [initialCore] at hK
  have hMatrix:=h.matrix
  rw [hK] at hMatrix
  change readMatrix final.memory (final.indices 21) (initial.indices 0)=
    readMatrix initial.memory (initial.indices 91086) (initial.indices 0)+
      Matrix.of (fun i j=>((sigma*fieldScale X*fieldScale Y*c^2:ℝ):ℂ)*
        ((X.mulVec v) i*(Matrix.vecMul v Y) j)) at hMatrix
  rw [hFlat] at hMatrix
  exact hMatrix

theorem column_norm_bound {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    ‖column (NLAIndividualMatrixVector.readVector (initial.indices 0) final.memory (final.indices 17))‖ ≤ 1 := by
  rw [column_norm,←flat_vector_eq initial final]
  exact h.norm_window.2

theorem column_Gram {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    (column (NLAIndividualMatrixVector.readVector (initial.indices 0) final.memory (final.indices 17)))ᴴ*
      column (NLAIndividualMatrixVector.readVector (initial.indices 0) final.memory (final.indices 17))=
      Matrix.diagonal (fun _ : Fin 1=>((gram initial final:ℝ):ℂ)) := by
  have hg:=NLARootOldPoleInitialRuntimeOutputViews.flat_Gram h
  rw [flat_vector_eq initial final] at hg
  exact hg

end NLARootOldPoleRuntimeMeaning
end
