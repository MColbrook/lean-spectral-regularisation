module

public import SpectralRegularisation.Implementation.RootIndividualRoundPricedPhaseWork
public import SpectralRegularisation.Implementation.RootIndividualPhaseLevelClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAExternalUniformMatrixBackend
open scoped Matrix.Norms.L2Operator

def phaseRateConstant (be : UniformBackend) : ℝ :=
  81*NLARootFirstIndividualPhase.absorptionConstant be+4*33^2*((2:ℝ)^24)^2*variablePhaseConstant

theorem executed_phase_component (be : UniformBackend) {p : Parameters} {A base : CMatrix p.n}
    {b r f : MachineState} {round v : ℕ} (h : RoundObservation p A base round b r f)
    (level : b.indices 91010=p.L) (radius : b.registers 106180=p.radius) (delta : b.registers 90000=p.delta)
    (ef : execute secondSelector v {b with pc:=0}=some f) (hf : Halted secondSelector f) :
    ∃ (d j t w : ℕ) (last : MachineState),
      execute (roundPhase be) (5+1+(v+1+d)+1+4+1+j+1+t+1+w) {b with pc:=0}=some last ∧
      Halted (roundPhase be) last ∧ d≤5+20000*(p.n+1)^2 ∧ j≤4+80*(p.n+1)^2 ∧
      t≤NLARootFirstIndividualPencil.clock p.n ∧ (w:ℝ)≤phaseRateConstant be*((p.n:ℝ)+1)^2*(p.L:ℝ)^4 := by
  obtain ⟨d,j,t,w,k,Ab,Ad,g,pen,last,y,_,ew,hw,_,_,_,_,_,_,_,_,cd,cj,ct,cw,amplitude,ad⟩:=
    round_coordinate_phase_with_budget be h level radius delta ef hf
  exact ⟨d,j,t,w,last,ew,hw,cd,cj,ct,cw.trans (original_round_phase_clock be p amplitude ad)⟩

end NLARootIndividualReference
end
