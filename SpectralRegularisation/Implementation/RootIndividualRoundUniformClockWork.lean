module

public import SpectralRegularisation.Implementation.RootIndividualRoundCompactedRootClockWork
public import SpectralRegularisation.Implementation.RootIndividualRoundCompactScanWork
public import SpectralRegularisation.Implementation.RootIndividualExecutedPhaseClockWork
public import SpectralRegularisation.Implementation.RootTerminalUniformRootChargeWork
public import SpectralRegularisation.Implementation.RootTerminalStaticPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootRecurrentSelector NLARootTerminalClock
  NLARootTerminalContinuation NLARootReferenceContinuation NLARootGeneralGenerator
open scoped Matrix.Norms.L2Operator

def correctedStepCoefficient (q R : ℕ) (be : UniformBackend) (C : ℝ) : ℝ :=
  3000000+20000+abs (phaseRateConstant be)+abs (fixedCoefficient q R C)+
    abs (uniformRootCoefficient (compactedRootFrontConstant q R))+1

theorem corrected_step_coefficient_positive (q R : ℕ) (be : UniformBackend) (C : ℝ) :
    0<correctedStepCoefficient q R be C := by unfold correctedStepCoefficient;positivity

theorem level_price_lift (p : Parameters) (C : ℝ) (e : ℕ) (he : e≤11) :
    C*((p.n:ℝ)+1)^2*(p.L:ℝ)^e≤abs C*((p.n:ℝ)+1)^2*(p.L:ℝ)^11 := by
  have L : (1:ℝ)≤p.L:=by exact_mod_cast p.level_positive
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _))
    (pow_le_pow_right₀ L he) (pow_nonneg (by linarith) e)
    (mul_nonneg (abs_nonneg C) (sq_nonneg _))

/-- One actual corrected individual step, including its scan, has a uniform
quadratic dimension bound with eleven powers of the dyadic level. -/
theorem compacted_corrected_step_clock {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} {b r f : MachineState} {round v : ℕ}
    (h : StoredRound p A base round b) (ctl : RoundControls p b)
    (layout : NLARootTerminalCompact.Layout p.n b) (obs : RoundObservation p A base round b r f)
    (next : f.indices 114016=1) (acc : accelerated p)
    (ef : execute secondSelector v {b with pc:=0}=some f) (hf : Halted secondSelector f)
    (vc : v≤3000000*(p.n+1)^2*p.L) :
    ∃ (ticks : ℕ) (last : MachineState),execute (roundCorrected sch be) ticks {b with pc:=0}=some last ∧
      Halted (roundCorrected sch be) last ∧ StoredRound p A base (round+1) last ∧
      (ticks:ℝ)≤correctedStepCoefficient q R be C*((p.n:ℝ)+1)^2*(p.L:ℝ)^11 := by
  obtain ⟨d,j,t,w,a,c,root,ar,Ab,Ad,ready,last,ex,hx,_,live,_,_,_,_,_,_,_,_,_,ledger,_,norms,mat,_,
    cd,cj,ct,cw,ca,cc,_,_,car,front,amp,ad,charged⟩:=
    round_corrected_from_compacted_scan_priced sch hq be adopt obs next acc ctl.level ctl.radius ctl.delta ef hf h ctl layout
  let ticks:=5+1+(v+1+d)+1+4+1+j+1+t+1+w+1+(a+1+(c+1+(23+1+(root+1+(10+1+ar)))))
  let B:=((p.n:ℝ)+1)^2*(p.L:ℝ)^11
  have cdR : (d:ℝ)≤5+20000*((p.n:ℝ)+1)^2:=by exact_mod_cast cd
  have cjR : (j:ℝ)≤4+80*((p.n:ℝ)+1)^2:=by exact_mod_cast cj
  have ctR : (t:ℝ)≤(NLARootFirstIndividualPencil.clock p.n:ℝ):=by exact_mod_cast ct
  have caR : (a:ℝ)≤29+2*(NLAIndividualComplexRankOneUpdateCode.coefficient q R:ℝ)*((p.n:ℝ)+1)^2:=by exact_mod_cast ca
  have ccR : (c:ℝ)≤27+2*(NLAVectorNormalizationProgram.clock p.n:ℝ):=by exact_mod_cast cc
  have raw : (ticks:ℝ)≤(v:ℝ)+(w:ℝ)+(root:ℝ)+staticTime q R p.n C+20000*((p.n:ℝ)+1)^2:=by
    have n0 : (0:ℝ)≤p.n:=Nat.cast_nonneg _
    have H0 : (0:ℝ)≤NLAIndividualAllocatedDirectionsProgram.headerAssignments.length:=Nat.cast_nonneg _
    have sq:=sq_nonneg ((p.n:ℝ)+1)
    dsimp only [ticks,staticTime]
    push_cast at car ⊢
    nlinarith only [cdR,cjR,ctR,caR,ccR,car,n0,H0,sq]
  have phase : (w:ℝ)≤phaseRateConstant be*((p.n:ℝ)+1)^2*(p.L:ℝ)^4:=by
    exact cw.trans (by simpa only [phaseRateConstant] using original_round_phase_clock be p amp ad)
  have wB : (w:ℝ)≤abs (phaseRateConstant be)*B:=by
    simpa only [B,mul_assoc] using phase.trans (level_price_lift p (phaseRateConstant be) 4 (by decide))
  have rootB : (root:ℝ)≤abs (uniformRootCoefficient (compactedRootFrontConstant q R))*B:=by
    simpa only [B,mul_assoc] using
      (charged.trans (uniform_root_charge p (compactedRootFrontConstant q R) (ready.indices 31) front)).trans
        (level_price_lift p (uniformRootCoefficient (compactedRootFrontConstant q R)) 11 (by decide))
  have staticB : staticTime q R p.n C≤abs (fixedCoefficient q R C)*B:=by
    simpa only [B,mul_assoc] using (phase_free_clock q R C p).2.trans
      (level_price_lift p (fixedCoefficient q R C) 6 (by decide))
  have lp : p.L≤p.L^11:=by simpa only [pow_one] using Nat.pow_le_pow_right p.level_positive (by decide : 1≤11)
  have vt:=vc.trans (Nat.mul_le_mul_left (3000000*(p.n+1)^2) lp)
  have vB : (v:ℝ)≤3000000*B:=by
    have realBound : (v:ℝ)≤3000000*((p.n:ℝ)+1)^2*(p.L:ℝ)^11:=by exact_mod_cast vt
    simpa only [B,mul_assoc] using realBound
  have unit : (1:ℝ)≤(p.L:ℝ)^11:=one_le_pow₀ (by exact_mod_cast p.level_positive)
  have extraB : 20000*((p.n:ℝ)+1)^2≤20000*B:=by
    simpa only [B,mul_assoc,mul_one] using mul_le_mul_of_nonneg_left unit (by positivity : (0:ℝ)≤20000*((p.n:ℝ)+1)^2)
  have B0 : 0≤B:=by dsimp only [B];positivity
  have cost : (ticks:ℝ)≤correctedStepCoefficient q R be C*B:=by
    calc
      _≤(v:ℝ)+(w:ℝ)+(root:ℝ)+staticTime q R p.n C+20000*((p.n:ℝ)+1)^2:=raw
      _≤3000000*B+abs (phaseRateConstant be)*B+
          abs (uniformRootCoefficient (compactedRootFrontConstant q R))*B+abs (fixedCoefficient q R C)*B+20000*B:=
        add_le_add (add_le_add (add_le_add (add_le_add vB wB) rootB) staticB) extraB
      _≤(3000000*B+abs (phaseRateConstant be)*B+
          abs (uniformRootCoefficient (compactedRootFrontConstant q R))*B+abs (fixedCoefficient q R C)*B+20000*B)+B:=le_add_of_nonneg_right B0
      _=_:=by unfold correctedStepCoefficient;ring
  exact ⟨ticks,last,ex,hx,⟨h.seed,ledger,mat,live,norms⟩,by simpa only [B,mul_assoc] using cost⟩

end NLARootIndividualReference
end
