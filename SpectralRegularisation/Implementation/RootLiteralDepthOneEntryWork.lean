module

public import SpectralRegularisation.Implementation.RootDepthOneStoredWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionEndpointWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootDepthOne
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootTerminalCompact NLARootIndividualReference NLARootLiteralFirstSelection NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator

/-- The accelerated depth-one child starts on the ordinary Challenge input. Its
updated m, radius, level and selector allowance are physical register values.
The five compact arrays already satisfy the zero-update round invariant. -/
theorem literal_depth_one_entry :
    ∃ (code : Program) (K : ℝ), 0<K ∧
      ∀ (n : ℕ) (A : CMatrix n) (δ : ℝ), 2^20≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
        ∃ (p : Parameters) (dimension : p.n=n) (base : CMatrix p.n) (ticks : ℕ) (f : MachineState),
          p.depth=1 ∧ p.delta=δ ∧ execute code ticks (initialState n A δ)=some f ∧ Halted code f ∧
          StoredRound p (cast (congrArg CMatrix dimension.symm) A) base 0 f ∧ RoundControls p f ∧
          Layout p.n f ∧ f.indices 107800=1 ∧
          (ticks:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12+
            (4*squareWords n+12*compactEnd n+10000*(n+1)+200*(p.L+1)+130:ℕ) := by
  obtain ⟨seed,first,K,_,hp,all⟩:=exists_verified_literal_first_selection
  refine ⟨sequenceProgram first seedProgram,K,hp,?_⟩
  intro n A δ large normA pos half
  obtain ⟨st,_,s,p,ef,hf,res,_,_,cost⟩:=all n A δ (by omega) pos half normA
  have dim:=res.parameter_n
  subst n
  obtain ⟨t,g,r,rad,base,run,halt,clock,valid,ctrl,l,d⟩:=seed_stored res normA large
  let q:=retarget p r rad
  let f:=relocateState first.length g
  have stored : StoredRound q A base 0 f:=stored_round_frame valid rfl (fun i _=>rfl)
  have cc : RoundControls q f:={ctrl with}
  have la : Layout p.n f:={l with}
  refine ⟨q,rfl,base,st+1+t,f,rfl,res.parameter_delta,execute_sequence _ _ _ _ _ _ _ ef hf run,
    halted_sequence _ _ _ halt,stored,cc,la,d,?_⟩
  have cap : t+1≤4*squareWords p.n+12*compactEnd p.n+10000*(p.n+1)+200*(p.L+1)+130:=by omega
  have realCap:=(Nat.cast_le (α:=ℝ)).mpr cap
  change ((st+1+t:ℕ):ℝ)≤K*(p.n:ℝ)^3*(Real.log ((p.n:ℝ)/δ))^12+
    ((4*squareWords p.n+12*compactEnd p.n+10000*(p.n+1)+200*(p.L+1)+130:ℕ):ℝ)
  push_cast at realCap ⊢
  linarith only [realCap,cost]

#print axioms literal_depth_one_entry
end NLARootDepthOne
end
