module

public import SpectralRegularisation.Implementation.RootAssemblyPricedMixedWithSelectedRowsWork
public import SpectralRegularisation.Implementation.RootAssemblyBatchSolverWitnessWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
namespace NLARootBatch.MixedReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootGeneralGenerator NLAExternalUniformMatrixBackend NLARootDepthZero NLARootDepthOne NLARootDepthTwo
open scoped Matrix.Norms.L2Operator

/-- A single physically executed batch body and its uniform charges. This
interface has no moment, target-norm, spectral or other analytic oracle. -/
def UniformPricedBatchActionsWithSelectedRows (batch : Program) (phase bill : Parameters→ℝ) (P B : ℝ) : Prop :=
  0≤P ∧ 0≤B ∧ (∀ p,0≤phase p ∧ 0≤bill p) ∧
    (∀ (p : Parameters) (A base : CMatrix p.n),accelerated p → BatchAction batch p A base (phase p) (bill p)) ∧
    (∀ p : Parameters,accelerated p → phase p≤P*((p.n:ℝ)^(1+NLARootGlobalExponentBudget.localOverheadExponent)+(p.n:ℝ)*(paperM p.n p.depth:ℝ))*(p.L:ℝ)^11) ∧
    (∀ p : Parameters,accelerated p → bill p≤B*(p.n:ℝ)^3*(p.L:ℝ)^12)

/-- Discharge both original-input completion contracts with the same actual
batch body, then use the existing complete seven-clause/public-clock proof.
The remaining hypothesis must be proved for the concrete batch execution. -/
theorem full_challenge_from_uniform_priced_batch_actions_with_selected_rows (batch : Program) (phase bill : Parameters→ℝ) (P B : ℝ)
    (actual : UniformPricedBatchActionsWithSelectedRows batch phase bill P B) :
    ∃ (code : Program) (C K : ℝ) (d : ℕ),0<C ∧ 0<K ∧
      ∀ (n : ℕ),2≤n → ∀ (A : CMatrix n),‖A‖≤1 → ∀ (δ : ℝ),0<δ → δ<1/2 →
        ∃ (ticks : ℕ) (s : MachineState),execute code ticks (initialState n A δ)=some s ∧ Halted code s ∧
          CorrectOutput A δ C (decodeOutput n s.memory) ∧
          (ticks:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^d := by
  obtain ⟨hP,hB,non,actions,phases,bills⟩:=actual
  obtain ⟨q,R,sch,A,hq,_,_,_,adopt⟩:=uniform_retained_adoption
  obtain ⟨be⟩:=exists_uniform_backend_below_238
  obtain ⟨middleEntry,makeMiddlePrefix⟩:=priced_middle_prefix_with_selected_rows_from_batch_actions sch hq be adopt
  obtain ⟨middlePrice,hmiddlePrice,middlePrefix⟩:=makeMiddlePrefix batch phase bill P B hP hB non
    (fun p A base _ acc=>actions p A base acc) (fun p _ acc=>phases p acc) (fun p _ acc=>bills p acc)
  obtain ⟨rootEntry,makeRootPrefix⟩:=priced_root_prefix_with_selected_rows_from_batch_actions sch hq be adopt
  obtain ⟨rootPrice,hrootPrice,rootPrefix⟩:=makeRootPrefix batch phase bill P B hP hB non
    (fun p A base _ acc=>actions p A base acc) (fun p _ acc=>phases p acc) (fun p _ acc=>bills p acc)
  obtain ⟨middlePilot,build⟩:=full_output_with_batch_solver_witness
  obtain ⟨middleBatch,Z,hZ,middleComplete⟩:=middle_completion_from_priced_mixed_prefix middlePilot
    (mixedOrdinary middleEntry sch be batch) hmiddlePrice sch hq be adopt middlePrefix
  obtain ⟨rootPilot,middle,U,hU,solves,finish⟩:=build middleBatch Z hZ.le middleComplete
  obtain ⟨rootBatch,W,hW,rootComplete⟩:=root_completion_from_priced_mixed_prefix rootPilot
    (mixedOrdinary rootEntry sch be batch) middle hrootPrice hU solves rootPrefix
  obtain ⟨code,K,hK,correct⟩:=finish rootBatch W hW.le rootComplete
  have cpos:0<rootConstant:=lt_of_lt_of_le (by positivity : 0<(2:ℝ)^100) (le_max_left _ _)
  exact ⟨code,rootConstant,K,12,cpos,hK,fun n hn A norm δ pos half=>correct n A δ hn norm pos half⟩
#print axioms full_challenge_from_uniform_priced_batch_actions_with_selected_rows
end NLARootBatch.MixedReference
end
