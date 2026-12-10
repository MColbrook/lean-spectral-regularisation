module

public import SpectralRegularisation.Implementation.RootTerminalFastDirectionsEndWork
public import SpectralRegularisation.Implementation.RootTerminalFastEnergyClockWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootLocalStagePotential
  NLARootTerminalExecution NLARootTerminalDirection NLARootTerminalAdjust NLARootTerminalNominal NLARootLiteralFirstSelection
  NLAIndividualAllocatedDirectionsState NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment
  NLAMatrixMemoryRefinement NLARootRecurrentSelector NLARootIndividualReference NLARootInstalledArrayViews
open NLARootTerminalFastNorm
open scoped Matrix.Norms.L2Operator

theorem quadratic_directions_end {p : Parameters} {b r s : MachineState}
    (fit : InstalledNorms p b) (h : LoopScan p b r s) (frame : Frame b s) (terminal : ¬accelerated p) (bad : s.indices 114013≠0)
    (words : ∀ i : Fin p.n,
      NLAPolynomialDegree.readComplex s.memory (s.indices 114002) i.val=(columnNormSq p.n b i:ℂ) ∧
      NLAPolynomialDegree.readComplex s.memory (s.indices 114003) i.val=(rowNormSq p.n b i:ℂ)) :
    ∃ (ticks : ℕ) (f : MachineState) (i : Fin p.n),
      execute fastDirections ticks {s with pc:=0}=some f ∧ Halted fastDirections f ∧
      ticks ≤ (NLAIndividualAllocatedDirectionsProgram.headerAssignments.length+121000)*(p.n+1)^2*p.L^2 ∧
      Qterm p<‖basisProjector (matrix p.n s 120002) (matrix p.n s 120003) i‖ /
        NLASpectralBounds.nearestGap (nodes p.n s) i ∧ Directions p.n s f i ∧ f.indices 31=directionEnd p.n (s.indices 31) := by
  obtain ⟨t,f,i,run,halt,clock,violation,directions,front⟩:=fast_directions_end fit h frame terminal bad words
  let area:=(p.n+1)^2*p.L^2
  let head:=NLAIndividualAllocatedDirectionsProgram.headerAssignments.length
  have level:=(p.level_positive)
  have l2 : 1≤p.L^2:=Nat.one_le_pow _ _ level
  have ac : (p.n+1)^2≤area:=Nat.le_mul_of_pos_right _ l2
  have one : 1≤area:=by
    have q : 1≤(p.n+1)^2:=Nat.one_le_pow _ _ (by omega)
    exact q.trans ac
  have nc : p.n≤area:=by
    have q : p.n≤(p.n+1)^2:=by nlinarith only
    exact q.trans ac
  have hd : head≤head*area:=Nat.le_mul_of_pos_right _ one
  have scaled:=NLARootTerminalFastNorm.energy_clock_quadratic p.n p.L level
  change 12*(Nat.clog 2 (recurringBits p+1)+1)^2≤120000*(p.n+1)^2*p.L^2 at scaled
  have phaseCost : 12*(Nat.clog 2 (recurringBits p+1)+1)^2≤120000*area:=by simpa [area,Nat.mul_assoc] using scaled
  refine ⟨t,f,i,run,halt,?_,violation,directions,front⟩
  change t≤(head+121000)*(p.n+1)^2*p.L^2
  rw [Nat.mul_assoc]
  change t≤(head+121000)*area
  change t≤head+500*(p.n+1)^2+178*p.n+12*(Nat.clog 2 (recurringBits p+1)+1)^2+300 at clock
  nlinarith only [clock,hd,ac,nc,phaseCost,one]

#print axioms quadratic_directions_end
end NLARootTerminalContinuation
end
