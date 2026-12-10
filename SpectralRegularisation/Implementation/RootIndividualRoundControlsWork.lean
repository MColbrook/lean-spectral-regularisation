module

public import SpectralRegularisation.Implementation.RootIndividualRoundSelectorGuardWork
public import SpectralRegularisation.Implementation.RootGuardPenaltyParametersWork
public import SpectralRegularisation.Implementation.RootIndividualRoundObservationWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootReferenceContinuation NLABalancedRecoveryStageSequence NLARootTerminalContinuation
open scoped Matrix.Norms.L2Operator

structure RoundControls (p : Parameters) (s : MachineState) : Prop where
  level : s.indices 91010=p.L
  radius : s.registers 106180=p.radius
  delta : s.registers 90000=p.delta
  scanRadius : s.registers 114000=p.radius
  threshold : s.registers 114001=if p.n<1048576 then Qterm p else Q p
  allowance : s.indices 114004=if p.n<1048576 then 0 else paperM p.n p.depth

def keepRoundControls (code : Program) : Program :=
  NLARootSelectorParameters.guarded (NLARootPenaltyParameters.guarded code)

/-- Two fixed register guards protect the six controls needed to run the next
selector and phase search. Each guard costs eleven RAM instructions. -/
theorem keep_round_controls (code : Program) (s last : MachineState) (t : ℕ) {p : Parameters}
    (controls : RoundControls p s) (ex : execute code t {s with pc:=0}=some last) (halt : Halted code last) :
    ∃ out, execute (keepRoundControls code) (t+22) {s with pc:=0}=some out ∧
      Halted (keepRoundControls code) out ∧ RoundControls p out ∧ out.memory=last.memory ∧
      ∀ i, i ∈ [0,31,120001,120002,120003,120004,118000] → out.indices i=last.indices i := by
  obtain ⟨mid,em,hm,mm,md,mr,ml,_,mi⟩:=NLARootPenaltyParameters.guarded_run code s last t ex halt
  obtain ⟨out,eo,ho,om,rad,thr,mode,_,ix,rs⟩:=
    NLARootSelectorParameters.guarded_run_reals _ s mid _ em hm
  refine ⟨out,?_,ho,⟨(ix _ (by decide) (by decide) (by decide)).trans (ml.trans controls.level),
    (rs _ (by decide) (by decide) (by decide)).trans (mr.trans controls.radius),
    (rs _ (by decide) (by decide) (by decide)).trans (md.trans controls.delta),
    rad.trans controls.scanRadius,thr.trans controls.threshold,mode.trans controls.allowance⟩,
    om.trans mm,?_⟩
  · rw [show t+22=5+1+(5+1+t+1+4)+1+4 by omega]
    exact eo
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    exact (ix i (by omega) (by omega) (by omega)).trans (mi i (by omega) (by omega) (by omega))

end NLARootIndividualReference
end
