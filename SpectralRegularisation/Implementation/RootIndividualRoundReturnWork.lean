module

public import SpectralRegularisation.Implementation.RootIndividualRoundObservationWork
public import SpectralRegularisation.Implementation.RootDecodeInstalledReferenceWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootTerminalContinuation NLARootRecurrentSelector NLARootInstalledPublication
  NLARootAssemblyFirstPublicLayout NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator

theorem observed_zero_return {p : Parameters} {A base : CMatrix p.n} {j : ℕ}
    {b ready f : MachineState} (h : RoundObservation p A base j b ready f)
    (zero : f.indices 114013=0) :
    CorrectOutput A p.delta ((2:ℝ)^100) (referenceOutput p.n A f) := by
  have window := terminal_ledger_window h.seed h.ledger
  have close : ‖physicalB p.n b-A‖<p.delta :=
    lt_trans window.2.1 (by linarith only [p.delta_positive])
  have output := correct_after_zero_count A (physicalB p.n b) (physicalX p.n b) (physicalW p.n b)
    (physicalValues p.n b) h.result h.scan_dimension h.threshold close h.ledger.norm
    h.left_inverse h.right_inverse h.diagonalization h.injective h.scores zero
  obtain ⟨B,_,X,W,V⟩ := read_after_selector h.frame h.live
  simpa only [referenceOutput,B,X,W,V] using output

theorem publish_observed_zero :
    ∃ (suffix : Program) (J : ℝ), 0<J ∧
      ∀ (code : Program) (p : Parameters) (A base : CMatrix p.n) (j t : ℕ) (b ready f : MachineState),
        RoundObservation p A base j b ready f →
        execute code t (initialState p.n A p.delta)=some f → Halted code f →
        ∃ (u k : ℕ) (copy final : MachineState),
          execute (fixedProgram code) u (initialState p.n A p.delta)=some copy ∧
          Halted (fixedProgram code) copy ∧ copy.indices 28=f.indices 114013 ∧
          execute (sequenceProgram (fixedProgram code) suffix) (u+1+k) (initialState p.n A p.delta)=some final ∧
          Halted (sequenceProgram (fixedProgram code) suffix) final ∧
          u≤2*t+6*NLALiteralInputCopy.length p.n+38 ∧ (k:ℝ)≤J*(p.n:ℝ)^3 ∧
          (copy.indices 28=0 → CorrectOutput A p.delta ((2:ℝ)^100) (decodeOutput p.n final.memory)) := by
  obtain ⟨suffix,J,hJ,emit⟩ := decoded_publication
  refine ⟨suffix,J,hJ,?_⟩
  intro code p A base j t b ready f obs run halt
  obtain ⟨u,k,copy,final,eu,hu,bad,_,ek,hk,uc,kc,value⟩ :=
    emit code p.n A p.delta t f (by have := p.order; omega) run halt
  refine ⟨u,k,copy,final,eu,hu,bad,ek,hk,uc,kc,?_⟩
  intro zero
  rw [value]
  exact publish_correct A f _ _ (observed_zero_return obs (bad ▸ zero))

end NLARootIndividualReference
end
