module

public import SpectralRegularisation.Implementation.RootAssemblyEmptyTrailingFactorsWork
public import SpectralRegularisation.Implementation.RootAssemblyTerminalDecodedLoopWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootLiteralFirstSelection NLABalancedRecoveryStageSequence NLARootInstalledPublication
  NLARootTerminalContinuation NLARootAssemblyFirstPublicLayout
open scoped Matrix.Norms.L2Operator

/-- The measured zero-count accelerated reference is published from an actual
ordinary prefix. No recursive call is made in the empty-trailing branch. -/
theorem publish_empty_trailing :
    ∃ (suffix:Program) (D:ℝ),0<D ∧ ∀ (pre:Program) {p:Parameters} {A base:CMatrix p.n}
      {b r scan last:MachineState} {j time:ℕ},RoundObservation p A base j b r scan → accelerated p → scan.indices 114013=0 →
      execute pre time (initialState p.n A p.delta)=some last → Halted pre last →
      referenceOutput p.n A last=referenceOutput p.n A scan →
      ∃ (u k:ℕ) (f:MachineState),execute (sequenceProgram (fixedProgram pre) suffix) (u+1+k) (initialState p.n A p.delta)=some f ∧
        Halted (sequenceProgram (fixedProgram pre) suffix) f ∧ u≤2*time+6*NLALiteralInputCopy.length p.n+38 ∧
        (k:ℝ)≤D*(p.n:ℝ)^3 ∧ CorrectOutput A p.delta ((2:ℝ)^100) (decodeOutput p.n f.memory) ∧
        ‖(decodeOutput p.n f.memory).perturbation‖<p.delta/3 ∧
        projectorMass (decodeOutput p.n f.memory)≤8*Q p*Real.sqrt p.n ∧ inverseGap A (decodeOutput p.n f.memory)≤Q p:=by
  obtain ⟨suffix,D,hD,publish⟩:=decoded_publication
  refine ⟨suffix,D,hD,?_⟩
  intro pre p A base b r scan last j time obs acc bad ex halt eq
  obtain ⟨correct,close,mass,gap⟩:=zero_trailing_factors obs acc bad
  have ref:CorrectOutput A p.delta ((2:ℝ)^100) (referenceOutput p.n A last):=eq ▸ correct
  obtain ⟨u,k,_,f,_,_,_,_,run,done,cu,ck,decoded⟩:=publish pre p.n A p.delta time last (by have h:=p.order;omega) ex halt
  rw [computed_agrees A last ref,eq] at decoded
  exact ⟨u,k,f,run,done,cu,ck,decoded.symm ▸ correct,decoded.symm ▸ close,decoded.symm ▸ mass,decoded.symm ▸ gap⟩
end NLARootIndividualReference
end
