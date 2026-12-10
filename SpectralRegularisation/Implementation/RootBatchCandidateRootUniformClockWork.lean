module

public import SpectralRegularisation.Implementation.RootBatchCandidateRootPhaseClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
namespace NLARootBatch.CandidateRootClock
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootPhaseParameters
  NLARootBatch.ExactHead NLAFFTClientReferencePencilLog NLAFFTClientReferenceScalarLog
  NLAFFTClientScalarLogBounds NLARootTerminalClock

def interpolationPhaseCoefficient : ℝ := ((interpolationConstant+240:ℕ):ℝ)*23328*10^5

theorem candidate_interpolation_phase_clock (p : Parameters) (k : ℕ) (rank : k≤phaseK p.n+1) :
    (interpolationBound p.n k:ℝ)≤ interpolationPhaseCoefficient*(p.n:ℝ)^(1+545/576:ℝ)*(p.L:ℝ)^5 := by
  have n1:1≤p.n:=by have:=p.order;omega
  have log:=terminal_log_size p
  have count:p.n+2≤3*p.n:=by omega
  have wt:degreeWeight p.n≤3*p.n*(10*p.L)^5:=Nat.mul_le_mul count (Nat.pow_le_pow_left log 5)
  have p23:(k+1)^2≤(k+1)^3:=Nat.pow_le_pow_right (by omega) (by decide)
  have degree:=degree_le_weight p.n
  have a:=Nat.mul_le_mul_left interpolationConstant (Nat.mul_le_mul_right (degreeWeight p.n) p23)
  have b:=Nat.mul_le_mul_right (240*(k+1)^3) degree
  have raw:interpolationBound p.n k≤(interpolationConstant+240)*(k+1)^3*degreeWeight p.n:=by
    unfold interpolationBound;nlinarith only [a,b]
  have width:(k+1)^3≤32*(phaseK p.n+1)^5:=by
    calc
      _≤(k+1)^5:=Nat.pow_le_pow_right (by omega) (by decide)
      _≤(2*(phaseK p.n+1))^5:=Nat.pow_le_pow_left (by omega) 5
      _=_:=by ring
  have natBill:interpolationBound p.n k≤
      (interpolationConstant+240)*(32*(phaseK p.n+1)^5)*(3*p.n*(10*p.L)^5):=
    raw.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ width) wt)
  have realBill:(interpolationBound p.n k:ℝ)≤
      ((interpolationConstant+240:ℕ):ℝ)*32*3*10^5*
        ((p.n:ℝ)*((phaseK p.n:ℝ)+1)^5)*(p.L:ℝ)^5:=by
    have cast: (interpolationBound p.n k:ℝ)≤((interpolationConstant+240:ℕ):ℝ)*
      (32*((phaseK p.n:ℝ)+1)^5)*(3*(p.n:ℝ)*(10*(p.L:ℝ))^5):=by exact_mod_cast natBill
    convert cast using 1 <;>ring
  have balance:=cofactor_phase_power_balance p.n n1
  calc
    _≤((interpolationConstant+240:ℕ):ℝ)*32*3*10^5*
        ((p.n:ℝ)*((phaseK p.n:ℝ)+1)^5)*(p.L:ℝ)^5:=realBill
    _≤((interpolationConstant+240:ℕ):ℝ)*32*3*10^5*
        (243*(p.n:ℝ)^(1+545/576:ℝ))*(p.L:ℝ)^5:=by gcongr
    _=_:=by unfold interpolationPhaseCoefficient;ring

def candidatePhaseCoefficient (F : ℕ) : ℝ :=
  interpolationPhaseCoefficient+4*preparationCoefficient+
    4*NLARootRecursionLogBudget.rootCoefficient*(inputLogConstant F)^12+169

theorem candidate_root_phase_clock (p : Parameters) (k F front : ℕ)
    (rank : k≤phaseK p.n+1) (cap : front≤F*(p.n+1)^3*p.L^8) :
    candidateCharge p.n k p.L front≤candidatePhaseCoefficient F*
      (p.n:ℝ)^(1+545/576:ℝ)*(p.L:ℝ)^11 := by
  let N:=(p.n:ℝ)^(1+545/576:ℝ)
  let V:=N*(p.L:ℝ)^11
  have n1:1≤p.n:=by have:=p.order;omega
  have L1:(1:ℝ)≤p.L:=by exact_mod_cast p.level_positive
  have lp:(1:ℝ)≤(p.L:ℝ)^11:=one_le_pow₀ L1
  have power:(p.n:ℝ)≤N:=by
    simpa only [N,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ)≤p.n by exact_mod_cast n1) (show (1:ℝ)≤1+545/576 by norm_num)
  have base:(1:ℝ)≤N:=by
    have n:(1:ℝ)≤p.n:=by exact_mod_cast n1
    exact n.trans power
  have nV:(p.n:ℝ)≤V:=power.trans (le_mul_of_one_le_right (by dsimp [N];positivity) lp)
  have one:(1:ℝ)≤V:=one_le_mul_of_one_le_of_one_le base lp
  have log:(p.L:ℝ)^5≤(p.L:ℝ)^11:=pow_le_pow_right₀ L1 (by decide)
  have interpolation:(interpolationBound p.n k:ℝ)≤ interpolationPhaseCoefficient*V:=by
    apply (candidate_interpolation_phase_clock p k rank).trans
    simpa only [V,N,mul_assoc] using mul_le_mul_of_nonneg_left log
      (show 0≤ interpolationPhaseCoefficient*N by unfold interpolationPhaseCoefficient N;positivity)
  have prep: (NLARootCirclePreparationExecution.preparationClock 2 p.n:ℝ)≤4*preparationCoefficient*V:=by
    have raw:=radix_two_preparation_clock p.n
    have shift:=shifted_dimension_power p.n n1 (7/4) (by norm_num) (by norm_num) (by norm_num)
    have P0:0≤preparationCoefficient:=by unfold preparationCoefficient;positivity
    have first:=raw.trans (mul_le_mul_of_nonneg_left shift P0)
    have first':(NLARootCirclePreparationExecution.preparationClock 2 p.n:ℝ)≤4*preparationCoefficient*N:=by
      simpa only [N,mul_assoc,mul_left_comm,mul_comm] using first
    have lift:=le_mul_of_one_le_right (show 0≤4*preparationCoefficient*N by dsimp [N];positivity) lp
    simpa only [V,mul_assoc] using first'.trans lift
  have variableCost:=mul_le_mul_of_nonneg_left (candidate_variable_root_clock p F front cap)
    NLARootRecursionLogBudget.root_coefficient_positive.le
  have variable':NLARootRecursionLogBudget.rootCoefficient*NLARootRecursionPositiveMass.weight p.n*
      (NLARootRecursionLogSize.inputLog p.n (2*NLALocalIterationRootPrecisionProgram.requestedBits p.n p.L)
        (NLARootCirclePreparationProgram.workspaceEnd 2 p.n (front+2*(p.n+1))):ℝ)^12≤
      (4*NLARootRecursionLogBudget.rootCoefficient*(inputLogConstant F)^12)*V:=by
    simpa only [V,N,mul_assoc,mul_left_comm,mul_comm] using variableCost
  unfold candidateCharge candidatePhaseCoefficient
  calc
    _≤(interpolationPhaseCoefficient+4*preparationCoefficient+
      4*NLARootRecursionLogBudget.rootCoefficient*(inputLogConstant F)^12+169)*V:=by
        nlinarith only [interpolation,prep,variable',nV,one]
    _=_:=by dsimp only [V,N];ring

theorem actual_candidate_root_phase_clock (p : Parameters) (s : MachineState) (k F front : ℕ)
    (rank : k≤phaseK p.n+1) (cap : front≤F*(p.n+1)^3*p.L^8)
    (dim : s.indices 0=p.n) (width : s.indices 1=k) (level : s.indices 91010=p.L) (arena : s.indices 31=front) :
    NLARootAdoptionRoot.timeBudget {s with pc:=0}≤candidatePhaseCoefficient F*
      (p.n:ℝ)^(1+545/576:ℝ)*(p.L:ℝ)^11 := by
  rw [actual_candidate_root_charge s p.n k p.L front dim width level arena]
  exact candidate_root_phase_clock p k F front rank cap
#print axioms candidate_interpolation_phase_clock
#print axioms candidate_root_phase_clock
#print axioms actual_candidate_root_phase_clock
end NLARootBatch.CandidateRootClock
end
