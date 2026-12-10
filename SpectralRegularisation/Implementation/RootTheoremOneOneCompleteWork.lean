module

public import SpectralRegularisation.Implementation.RootBatchCompleteUniformPhysicalActionsWork
public import SpectralRegularisation.Implementation.RootAssemblyFullChallengeWithSelectedRowsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
namespace NLARootBatch.MixedReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootGeneralGenerator NLAExternalUniformMatrixBackend NLARootDepthZero NLARootDepthOne NLARootDepthTwo
open scoped Matrix.Norms.L2Operator

/-- Theorem 1.1 in the public challenge language. Every program and every
runtime constant is chosen independently of the input dimension and matrix. -/
theorem complete_theorem_one_one :
    ∃ (code : Program) (C K : ℝ) (d : ℕ),0<C ∧ 0<K ∧
      ∀ (n : ℕ),2≤n → ∀ (A : CMatrix n),‖A‖≤1 → ∀ (δ : ℝ),0<δ → δ<1/2 →
        ∃ (ticks : ℕ) (s : MachineState),execute code ticks (initialState n A δ)=some s ∧ Halted code s ∧
          CorrectOutput A δ C (decodeOutput n s.memory) ∧
          (ticks:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^d := by
  obtain ⟨batch,phase,bill,P,B,actual⟩:=exists_complete_priced_batch_actions
  exact full_challenge_from_uniform_priced_batch_actions_with_selected_rows batch phase bill P B actual
end NLARootBatch.MixedReference
end
