module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseKernelWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseCurrentPencilWork

@[expose] public section

/-! Actual weighted discriminant output yields the mathematical
PhaseChoice postcondition. The first nominal coefficient is truly zero;
adjusted F and nominal F0 are not identified with each other. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPhase
open DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend

theorem phase_choice {backend : UniformBackend} {n t F Ab A j directionTicks : ℕ}
    {A0 : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions pencilInput initial kernel : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPencil.Result n A0 delta seedProgram p selected directions pencilInput initial directionTicks)
    (hk : Kernel backend n (NLARootFirstIndividualPencil.P n pencilInput)
      (NLARootFirstIndividualPencil.Q n pencilInput) p.radius initial kernel t F Ab A j z) :
    NLARootLocalStagePotential.PhaseChoice p (point p initial)
      (NLARootFirstIndividualPencil.F p.n initial) (nominal p initial) Ab 0 z := by
  have hN : p.n=n := h.parameters.1
  subst n
  have hC:=first_coefficient p initial
  refine ⟨?_,?_,?_,?_⟩
  · rw [hC]
    norm_num
  · have hBudget : (1:ℝ) ≤ Ab := by exact_mod_cast hk.budgets.1
    simpa using hBudget
  · simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hk.radial
  · intro w hw
    rw [hC]
    have hWeighted:=hk.weighted w hw
    rw [hk.scalar,←current_pencil h ((p.radius:ℂ)*w),←current_pencil h ((p.radius:ℂ)*z)] at hWeighted
    simpa only [point,NLARootFirstIndividualPencil.B,neg_zero] using hWeighted

end NLARootFirstIndividualPhase
end
