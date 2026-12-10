module

public import SpectralRegularisation.Implementation.SkinnyDenseSetupWork

@[expose] public section

noncomputable section
namespace NLASkinnyDenseGeometry
open NLASkinnyDenseProgram

theorem rect_source_end_le (rows cols source output : ℕ) :
    source+2*rows*cols ≤ NLARectangularConjugateTranspose.workspaceEnd rows cols source output := by
  have h := (NLARectangularConjugateTranspose.fresh_covers rows cols source output).1
  unfold NLARectangularConjugateTranspose.workspaceEnd NLARectangularConjugateTranspose.transposeBase
  omega

theorem local_workspace_ends (q R n w a b output : ℕ) :
    NLARectangularConjugateTranspose.workspaceEnd n n a (freshBase n w a b output) ≤ workspaceEnd q R n w a b output ∧
    NLARectangularConjugateTranspose.workspaceEnd w n b (rightBase n w a b output) ≤ workspaceEnd q R n w a b output ∧
    NLADenseSkinnyGridInvariant.workspaceEnd q R n w (freshBase n w a b output) (rightBase n w a b output) (productBase n w a b output) ≤ workspaceEnd q R n w a b output ∧
    NLARectangularConjugateTranspose.workspaceEnd n w (productBase n w a b output) output ≤ workspaceEnd q R n w a b output := by
  unfold workspaceEnd
  exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)⟩

theorem temporary_ends (q R n w a b output : ℕ) :
    freshBase n w a b output+2*n*n ≤ workspaceEnd q R n w a b output ∧
    rightBase n w a b output+2*n*w ≤ workspaceEnd q R n w a b output ∧
    productBase n w a b output+2*n*w ≤ workspaceEnd q R n w a b output := by
  have h := (rect_source_end_le n w (productBase n w a b output) output).trans
    (local_workspace_ends q R n w a b output).2.2.2
  unfold productBase rightBase at *
  exact ⟨by omega,by omega,h⟩

theorem window_outside (lo hi base stop x : ℕ) (hlo : base ≤ lo) (hhi : hi ≤ stop)
    (hx : x < base ∨ stop ≤ x) : x < lo ∨ hi ≤ x := by omega

theorem left_windows (q R n w a b output x : ℕ)
    (hx : x < freshBase n w a b output ∨ workspaceEnd q R n w a b output ≤ x) :
    (x < freshBase n w a b output ∨ freshBase n w a b output+2*n*n ≤ x) ∧
    (x < NLARectangularConjugateTranspose.freshBase n n a (freshBase n w a b output) ∨
      NLARectangularConjugateTranspose.workspaceEnd n n a (freshBase n w a b output) ≤ x) := by
  constructor
  · exact window_outside _ _ _ _ x (le_refl _) (temporary_ends q R n w a b output).1 hx
  · apply window_outside _ _ _ _ x _ (local_workspace_ends q R n w a b output).1 hx
    unfold NLARectangularConjugateTranspose.freshBase
    omega

theorem right_windows (q R n w a b output x : ℕ)
    (hx : x < freshBase n w a b output ∨ workspaceEnd q R n w a b output ≤ x) :
    (x < rightBase n w a b output ∨ rightBase n w a b output+2*w*n ≤ x) ∧
    (x < NLARectangularConjugateTranspose.freshBase w n b (rightBase n w a b output) ∨
      NLARectangularConjugateTranspose.workspaceEnd w n b (rightBase n w a b output) ≤ x) := by
  have hBase : freshBase n w a b output ≤ rightBase n w a b output := by unfold rightBase;omega
  constructor
  · apply window_outside _ _ _ _ x hBase _ hx
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using (temporary_ends q R n w a b output).2.1
  · apply window_outside _ _ _ _ x _ (local_workspace_ends q R n w a b output).2.1 hx
    unfold NLARectangularConjugateTranspose.freshBase
    omega

theorem product_windows (q R n w a b output x : ℕ)
    (hx : x < freshBase n w a b output ∨ workspaceEnd q R n w a b output ≤ x) :
    (x < productBase n w a b output ∨ productBase n w a b output+2*n*w ≤ x) ∧
    (x < NLADenseSkinnySetup.freshBase n w (freshBase n w a b output) (rightBase n w a b output) (productBase n w a b output) ∨
      NLADenseSkinnyGridInvariant.workspaceEnd q R n w (freshBase n w a b output) (rightBase n w a b output) (productBase n w a b output) ≤ x) := by
  have hBase : freshBase n w a b output ≤ productBase n w a b output := by unfold productBase rightBase;omega
  constructor
  · exact window_outside _ _ _ _ x hBase (temporary_ends q R n w a b output).2.2 hx
  · apply window_outside _ _ _ _ x _ (local_workspace_ends q R n w a b output).2.2.1 hx
    have h := (NLADenseSkinnyGeometry.fresh_covers n w (freshBase n w a b output)
      (rightBase n w a b output) (productBase n w a b output)).2.2
    omega

theorem output_workspace_window (q R n w a b output x : ℕ)
    (hx : x < freshBase n w a b output ∨ workspaceEnd q R n w a b output ≤ x) :
    x < NLARectangularConjugateTranspose.freshBase n w (productBase n w a b output) output ∨
      NLARectangularConjugateTranspose.workspaceEnd n w (productBase n w a b output) output ≤ x := by
  apply window_outside _ _ _ _ x _ (local_workspace_ends q R n w a b output).2.2.2 hx
  unfold NLARectangularConjugateTranspose.freshBase productBase rightBase
  omega

end NLASkinnyDenseGeometry
