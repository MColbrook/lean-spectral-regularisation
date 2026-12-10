module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorArenaWordsWork

@[expose] public section

/-! The actual saved zero initializer constructs every field of the
reviewed GS invariant. No matrix factor, rank, orthogonality or flag
meaning is supplied to this constructor. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorGSInitial
open DeterministicSpectralRegularisation
open NLALocalIterationLowNumeratorGSData NLALocalIterationLowNumeratorArenaWords
open NLALocalIterationLowNumeratorCore NLALocalIterationLowNumeratorFactorization
open NLALocalIterationLowNumeratorInitializationData

theorem invariant_of_initialized {original final : MachineState} (h : Initialized original final) :
    Invariant original 0 final := by
  have hBasis : basis original final=0 := by
    funext i k
    exact initialized_basis_zero h i k
  have hCoefficients : coefficients original final=0 := by
    funext k j
    exact initialized_coefficients_zero h k j
  have hFlags : flags original final=0 := by
    funext k
    exact initialized_flags_zero h k
  refine ⟨initialized_core h,Nat.zero_le _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j hij
    simp [hBasis,columnPairing]
  · intro k
    have hv : (fun i=>basis original final i k)=(0 : Fin (original.indices 0) → ℂ) := by
      funext i
      simp [hBasis]
    rw [hv]
    exact (columnSpace (sourceMatrix original)).zero_mem
  · intro k
    simp [hFlags,hBasis,columnSquare]
  · intro k
    exact Or.inl (congrFun hFlags k)
  · intro k hk i
    simp only [hBasis,Matrix.zero_apply]
  · intro j hj k
    simp only [hCoefficients,Matrix.zero_apply]
  · intro j hj
    omega
  · intro j hj
    omega
  · intro a ha
    rw [factorEnd_eq] at ha
    exact h.memory a ha
  · intro i hi
    exact h.indices i hi.1 hi.2.1
  · exact h.registers

end NLALocalIterationLowNumeratorGSInitial
end
