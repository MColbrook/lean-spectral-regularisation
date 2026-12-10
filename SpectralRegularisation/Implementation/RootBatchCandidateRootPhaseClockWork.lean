module

public import SpectralRegularisation.Implementation.RootBatchRadixTwoRootClockWork
public import SpectralRegularisation.Implementation.RootBatchCandidateRootLogAbsorptionWork
public import SpectralRegularisation.Implementation.RootIndividualPolynomialRootInputWork
public import SpectralRegularisation.Implementation.RootTerminalFixedRootPriceWork
public import SpectralRegularisation.Implementation.RootBatchMomentExponentBalanceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
namespace NLARootBatch.CandidateRootClock
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootTerminalClock NLARootPhaseParameters NLARootBatch.ExactHead

def inputLogConstant (F : ℕ) : ℝ :=
  (Nat.clog 2 (2^80+F+300)+19:ℕ)+300*(10/Real.log 2)+(12/11)*(8/Real.log 2)

theorem root_scale_cubic_front (n F : ℕ) :
    rootScale n (F*(n+1)^3)≤(2^80+F+300)*(n+1)^10 := by
  have one:1≤(n+1)^10:=one_le_pow₀ (by omega)
  have linear:n+1≤(n+1)^10:=by
    calc n+1=(n+1)^1:=by rw [pow_one]
         _≤(n+1)^10:=pow_le_pow_right₀ (by omega) (by decide)
  have ns:n≤(n+1)^10:=by omega
  have square:(n+1)^2≤(n+1)^10:=pow_le_pow_right₀ (by omega) (by decide)
  have nsquare:n^2≤(n+1)^10:=by apply le_trans _ square;gcongr;omega
  have cube:(n+1)^3≤(n+1)^10:=pow_le_pow_right₀ (by omega) (by decide)
  have big:128*n*n*(512*n)^8≤(128*512^8)*(n+1)^10:=by
    calc _=(128*512^8)*n^10:=by ring
         _≤_:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 10)
  have small:=Nat.mul_le_mul_left 128 nsquare
  have frontier:=Nat.mul_le_mul_left F cube
  have overhead:=Nat.mul_le_mul_left 146 linear
  have constant:=Nat.mul_le_mul_left 4 one
  unfold rootScale
  nlinarith only [big,small,frontier,overhead,constant,ns]

theorem candidate_root_input_log {n L front : ℕ} (F : ℕ) (level : 1≤L)
    (cap : front≤F*(n+1)^3*L^8) :
    (NLARootRecursionLogSize.inputLog n (2*NLALocalIterationRootPrecisionProgram.requestedBits n L)
      (NLARootCirclePreparationProgram.workspaceEnd 2 n (front+2*(n+1))):ℝ)≤
      (Nat.clog 2 (2^80+F+300)+19:ℕ)+(10/Real.log 2)*Real.log ((n:ℝ)+1)+
        (8/Real.log 2)*Real.log (L:ℝ) := by
  have poly: n+2*NLALocalIterationRootPrecisionProgram.requestedBits n L+
      NLARootCirclePreparationProgram.workspaceEnd 2 n (front+2*(n+1))+3≤
      (2^80+F+300)*(n+1)^10*L^8:=
    (raw_input_polynomial (F*(n+1)^3) level cap).trans
      (Nat.mul_le_mul_right (L^8) (root_scale_cubic_front n F))
  simpa [NLARootRecursionLogSize.inputLog,Nat.add_assoc] using
    polynomial_input_log (2^80+F+300) 10 8 (by omega) level poly

theorem shifted_dimension_power (n : ℕ) (positive : 1≤n) (e : ℝ)
    (e0 : 0≤e) (e2 : e≤2) (et : e≤1+545/576) :
    ((n:ℝ)+1)^e≤4*(n:ℝ)^(1+545/576:ℝ) := by
  have n1:(1:ℝ)≤n:=by exact_mod_cast positive
  have np:(0:ℝ)<n:=by positivity
  have scale:(2:ℝ)^e≤4:=by
    have h:=Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2 by norm_num) e2
    norm_num only [Real.rpow_two] at h
    norm_num at h ⊢
    exact h
  calc
    _≤(2*(n:ℝ))^e:=Real.rpow_le_rpow (by positivity) (by linarith) e0
    _=(2:ℝ)^e*(n:ℝ)^e:=Real.mul_rpow (by norm_num) np.le
    _≤4*(n:ℝ)^(1+545/576:ℝ):=mul_le_mul scale
      (Real.rpow_le_rpow_of_exponent_le n1 et) (Real.rpow_nonneg np.le e) (by norm_num)

theorem candidate_variable_root_clock (p : Parameters) (F front : ℕ)
    (cap : front≤F*(p.n+1)^3*p.L^8) :
    NLARootRecursionPositiveMass.weight p.n*
      (NLARootRecursionLogSize.inputLog p.n (2*NLALocalIterationRootPrecisionProgram.requestedBits p.n p.L)
        (NLARootCirclePreparationProgram.workspaceEnd 2 p.n (front+2*(p.n+1))):ℝ)^12≤
      4*(inputLogConstant F)^12*(p.n:ℝ)^(1+545/576:ℝ)*(p.L:ℝ)^11 := by
  have budget:=candidate_root_input_log F p.level_positive cap
  have two:0<Real.log 2:=Real.log_pos (by norm_num)
  have n1:(1:ℝ)≤(p.n:ℝ)+1:=by have:=Nat.cast_nonneg p.n (α:=ℝ);linarith
  have price:=batch_root_log_power_absorption n1 (by exact_mod_cast p.level_positive)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity : 0≤10/Real.log 2)
    (by positivity : 0≤8/Real.log 2) budget
  have weight:NLARootRecursionPositiveMass.weight p.n≤((p.n:ℝ)+1)^(19/10:ℝ):=by
    unfold NLARootRecursionPositiveMass.weight
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    exact_mod_cast (show max 1 p.n≤p.n+1 by omega)
  have first:=mul_le_mul_of_nonneg_right weight (show (0:ℝ)≤
    (NLARootRecursionLogSize.inputLog p.n (2*NLALocalIterationRootPrecisionProgram.requestedBits p.n p.L)
      (NLARootCirclePreparationProgram.workspaceEnd 2 p.n (front+2*(p.n+1))):ℝ)^12 by positivity)
  have shift:=shifted_dimension_power p.n (by have:=p.order;omega) (97/50) (by norm_num) (by norm_num) (by norm_num)
  calc
    _≤(inputLogConstant F)^12*((p.n:ℝ)+1)^(97/50:ℝ)*(p.L:ℝ)^11:=by
      simpa only [inputLogConstant,Nat.cast_add,Nat.cast_one] using first.trans price
    _≤(inputLogConstant F)^12*(4*(p.n:ℝ)^(1+545/576:ℝ))*(p.L:ℝ)^11:=by gcongr
    _=_:=by ring

def candidateCharge (n k L front : ℕ) : ℝ :=
  (NLAFFTClientReferencePencilLog.interpolationBound n k:ℝ)+
  (NLARootCirclePreparationExecution.preparationClock 2 n:ℝ)+
  NLARootRecursionLogBudget.rootCoefficient*NLARootRecursionPositiveMass.weight n*
    (NLARootRecursionLogSize.inputLog n (2*NLALocalIterationRootPrecisionProgram.requestedBits n L)
      (NLARootCirclePreparationProgram.workspaceEnd 2 n (front+2*(n+1))):ℝ)^12+11*(n:ℝ)+158

theorem actual_candidate_root_charge (s : MachineState) (n k L front : ℕ)
    (dim : s.indices 0=n) (width : s.indices 1=k) (level : s.indices 91010=L) (arena : s.indices 31=front) :
    NLARootAdoptionRoot.timeBudget {s with pc:=0}=candidateCharge n k L front := by
  let t:=NLARootAdoptionPrecisionProgram.prepared {s with pc:=0}
  have nd:NLALocalIterationStoredReference.order t=n:=
    (NLARootAdoptionRootFrames.prepared_index s 0 (by decide) (by decide)).trans dim
  have wd:NLALocalIterationStoredReference.width t=k:=
    (NLARootAdoptionRootFrames.prepared_index s 1 (by decide) (by decide)).trans width
  have fd:NLALocalIterationStoredReference.frontier t=front:=
    (NLARootAdoptionRootFrames.prepared_index s 31 (by decide) (by decide)).trans arena
  have bd:NLALocalIterationStoredReference.bits t=2*NLALocalIterationRootPrecisionProgram.requestedBits n L:=by
    have h:=NLARootAdoptionPrecisionProgram.prepared_bits {s with pc:=0}
    change NLALocalIterationStoredReference.bits t=2*NLALocalIterationRootPrecisionProgram.requestedBits (s.indices 0) (s.indices 91010) at h
    rw [dim,level] at h;exact h
  change NLALocalIterationCharpolyRootProgram.timeBudget t+17=_
  simp only [NLALocalIterationCharpolyRootProgram.timeBudget,NLALocalIterationCharpolyRootProgram.rootArena,
    nd,wd,fd,bd,candidateCharge]
  ring
#print axioms root_scale_cubic_front
#print axioms candidate_root_input_log
#print axioms shifted_dimension_power
#print axioms candidate_variable_root_clock
#print axioms actual_candidate_root_charge
end NLARootBatch.CandidateRootClock
end
