module

public import SpectralRegularisation.Implementation.RootDepthTwoCheckpointWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionEndpointWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootDepthTwo
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootTerminalCompact NLARootLiteralFirstSelection NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator

/-- Fixed ordinary-input program for a depth-two recursive child. It physically
initializes the five arrays and the depth-two radius and performs its own Qterm scan. -/
theorem literal_depth_two_entry :
    ∃ (code : Program) (K : ℝ), 0<K ∧
      ∀ (n : ℕ) (A : CMatrix n) (δ : ℝ), 2≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
        ∃ (p : Parameters) (dimension : p.n=n) (r : ℝ) (rad : RadiusAt p r)
          (base : CMatrix p.n) (ticks : ℕ) (f : MachineState),
          p.delta=δ ∧ execute code ticks (initialState n A δ)=some f ∧ Halted code f ∧
          TerminalSeed (terminal p r rad) (cast (congrArg CMatrix dimension.symm) A) base ∧
          PricedCheckpoint (terminal p r rad) base 0 {f with pc:=0} ∧
          (ticks:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12+
            (seedInitCost n p.L+200*(p.L+1)+11:ℕ) := by
  obtain ⟨seed,first,K,_,hp,all⟩:=exists_verified_literal_first_selection
  refine ⟨sequenceProgram first seedProgram,K,hp,?_⟩
  intro n A δ hn normA pos half
  obtain ⟨st,_,s,p,ef,hf,res,_,_,cost⟩:=all n A δ hn pos half normA
  have dim:=res.parameter_n
  subst n
  obtain ⟨t,g,r,rad,base,run,halt,clock,valid,cp⟩:=seed_checkpoint res normA
  refine ⟨p,rfl,r,rad,base,st+1+t,_,res.parameter_delta,
    execute_sequence _ _ _ _ _ _ _ ef hf run,halted_sequence _ _ _ halt,valid,cp,?_⟩
  have cap : t+1≤seedInitCost p.n p.L+200*(p.L+1)+11:=by omega
  have rt:=(Nat.cast_le (α:=ℝ)).mpr cap
  push_cast at rt ⊢
  linarith only [rt,cost]

#print axioms literal_depth_two_entry
end NLARootDepthTwo
end
