module

public import SpectralRegularisation.Implementation.RootAssemblyFrozenZeroFactorsWork
public import SpectralRegularisation.Implementation.RootAssemblyTerminalDecodedLoopWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootLiteralFirstSelection NLABalancedRecoveryStageSequence NLARootInstalledPublication
  NLARootTerminalContinuation NLARootAssemblyFirstPublicLayout
open NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator

/-- Publish the actual corrected frozen-label state directly after an
ordinary prefix. The input copy and public four-field output clocks are explicit. -/
theorem publish_frozen_zero :
    ∃ (suffix:Program) (D:ℝ),0<D ∧ ∀ (pre:Program) {p:Parameters} {A:CMatrix p.n}
      {s:MachineState} {time:ℕ} {scores:Fin p.n→ℝ} {flags:Finset (Fin p.n)},
      FrozenInstalled p A scores flags s → ‖A‖≤1 → accelerated p → flags.card=0 →
      execute pre time (initialState p.n A p.delta)=some s → Halted pre s →
      ∃ (u k:ℕ) (f:MachineState),execute (sequenceProgram (fixedProgram pre) suffix) (u+1+k) (initialState p.n A p.delta)=some f ∧
        Halted (sequenceProgram (fixedProgram pre) suffix) f ∧ u≤2*time+6*NLALiteralInputCopy.length p.n+38 ∧
        (k:ℝ)≤D*(p.n:ℝ)^3 ∧ CorrectOutput A p.delta ((2:ℝ)^100) (decodeOutput p.n f.memory) ∧
        ‖(decodeOutput p.n f.memory).perturbation‖<p.delta/3 ∧
        projectorMass (decodeOutput p.n f.memory)≤8*Q p*Real.sqrt p.n ∧ inverseGap A (decodeOutput p.n f.memory)≤Q p:=by
  obtain ⟨suffix,D,hD,publish⟩:=decoded_publication
  refine ⟨suffix,D,hD,?_⟩
  intro pre p A s time scores flags I normA acc zero ep hp
  obtain ⟨ok,close,mass,gap⟩:=frozen_zero_factors I normA acc zero
  obtain ⟨u,k,_,f,_,_,_,_,run,done,cu,ck,decoded⟩:=publish pre p.n A p.delta time s (by have h:=p.order;omega) ep hp
  rw [computed_agrees A s ok] at decoded
  exact ⟨u,k,f,run,done,cu,ck,decoded.symm ▸ ok,decoded.symm ▸ close,decoded.symm ▸ mass,decoded.symm ▸ gap⟩
end NLARootIndividualReference
end
