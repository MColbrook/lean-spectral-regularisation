module

public import SpectralRegularisation.Implementation.RootIndividualCompactedStretchPricedCountWork
public import SpectralRegularisation.Implementation.RootIndividualStretchCubicArithmeticWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootRecurrentSelector NLARootTerminalContinuation
  NLARootReferenceContinuation NLARootGeneralGenerator NLARootTerminalCompact

def individualStretchCoefficient (q R : ℕ) (be : UniformBackend) (C : ℝ) : ℝ :=
  8*(200*(compactedBodyCoefficient q R be C+4)+3002000)

theorem individual_stretch_coefficient_positive (q R : ℕ) (be : UniformBackend) (C : ℝ) :
    0 < individualStretchCoefficient q R be C := by
  have:=compacted_body_coefficient_positive q R be C
  unfold individualStretchCoefficient
  positivity

/-- The fixed compacted individual loop has uniform cubic work and stops
at the first genuinely nonindividual dispatch. -/
theorem compacted_stretch_uniform_clock {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {b : MachineState}
    (acc : accelerated p) (h : StoredRound p A base j b) (ctl : RoundControls p b) :
    ∃ (ticks k : ℕ) (f : MachineState),execute (compactedIndividualStretch sch be) ticks {b with pc:=0}=some f ∧
      Halted (compactedIndividualStretch sch be) f ∧ IndividualCheckpoint p A base k f ∧
      Layout p.n f ∧ f.indices 114016≠1 ∧ j≤k ∧ k-j<200*p.n*p.L ∧
      (ticks:ℝ) ≤ individualStretchCoefficient q R be C*(p.n:ℝ)^3*(p.L:ℝ)^12 := by
  obtain ⟨ticks,k,f,run,halt,checkpoint,layout,flag,lower,count,_,clock⟩:=
    compacted_stretch_priced_count sch hq be adopt acc h ctl
  have bodyPos:=compacted_body_coefficient_positive q R be C
  have bound:=counted_stretch_cubic (compactedBodyCoefficient q R be C) bodyPos.le p.level_positive
    (Nat.le_of_lt count) clock
  have n1 : (1:ℝ)≤p.n:=by exact_mod_cast (show 1≤p.n from le_trans (by decide) p.order)
  have twice : (p.n:ℝ)+1≤2*(p.n:ℝ):=by linarith only [n1]
  have dimension : ((p.n:ℝ)+1)^3≤8*(p.n:ℝ)^3:=by
    calc
      _≤(2*(p.n:ℝ))^3:=pow_le_pow_left₀ (by positivity) twice 3
      _=_:=by ring
  have factor : 0≤200*(compactedBodyCoefficient q R be C+4)+3002000:=by positivity
  have grow:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dimension factor)
    (pow_nonneg (Nat.cast_nonneg p.L) 12)
  refine ⟨ticks,k,f,run,halt,checkpoint,layout,flag,lower,count,?_⟩
  calc
    _≤(200*(compactedBodyCoefficient q R be C+4)+3002000)*((p.n:ℝ)+1)^3*(p.L:ℝ)^12:=bound
    _≤(200*(compactedBodyCoefficient q R be C+4)+3002000)*(8*(p.n:ℝ)^3)*(p.L:ℝ)^12:=grow
    _=_:=by unfold individualStretchCoefficient;ring

end NLARootIndividualReference
end
