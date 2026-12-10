module

public import SpectralRegularisation.Implementation.RootTerminalAdvanceChargeTraceWork
public import SpectralRegularisation.Implementation.RootTerminalPricedBodyWork
public import SpectralRegularisation.Implementation.RootTerminalCompactPhaseChargeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootTerminalClock
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootTerminalContinuation NLARootTerminalCompact NLARootTerminalExecution NLARootLocalStagePotential
  NLARootGeneralGenerator NLARootIndividualReference

theorem advance_front_shift (q R n f : ℕ) : advanceFront q R n f=f+advanceFront q R n 0 := by
  simp only [advanceFront,directionEnd,NLARootFirstIndividualUpdate.singleEnd,NLAIndividualComplexRankOneUpdateCode.endPointer,
    NLARootFirstIndividualPencil.liveEnd,NLARootFirstIndividualPencil.coefficientBase,NLARootFirstIndividualPencil.arena,
    NLAFFTClientReferenceCauchyPencilPairProgram.scratch,NLAFFTClientReferenceCauchyPencilPairProgram.coefficientBase,
    NLAReferenceCauchyPencilAugmentationData.endAddress,NLAReferenceCauchyPencilAugmentationData.rBase,
    NLAReferenceCauchyPencilAugmentationData.lBase,NLAReferenceCauchyPencilAugmentationData.kBottom,
    NLAReferenceCauchyPencilAugmentationData.kBase]
  ring

def frontierCoefficient (q R n : ℕ) := scanFrontCap n 1 (compactEnd n)+advanceFront q R n 0

theorem priced_front {q R n L f : ℕ} (level : 1≤L) (h : f≤scanFrontCap n L (compactEnd n)) :
    advanceFront q R n f≤frontierCoefficient q R n*L^8 := by
  let c:=NLALocalIterationCandidateStatisticsData.finalEnd n (compactEnd n)+5*n+2
  let tail:=advanceFront q R n 0
  have f' : f≤c+(2048*n)*L:=by dsimp only [c];unfold scanFrontCap scanDepthCap at h;omega
  have split : frontierCoefficient q R n=c+2048*n+tail:=by
    simp only [frontierCoefficient,scanFrontCap,scanDepthCap,c,tail];ring
  have hL : L≤L^8:=by simpa only [pow_one] using Nat.pow_le_pow_right level (by decide : 1≤8)
  rw [advance_front_shift,split]
  calc
    _ ≤ c*L+2048*n*L+tail*L :=
      Nat.add_le_add (f'.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ level) _)) (Nat.le_mul_of_pos_right _ level)
    _ = (c+2048*n+tail)*L := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hL

def staticTime (q R n : ℕ) (C : ℝ) : ℝ :=
  ((NLAIndividualAllocatedDirectionsProgram.headerAssignments.length+500*(n+1)^2+178*n+16+255
    +80*(n+1)^2+17+NLARootFirstIndividualPencil.clock n
    +29+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(n+1)^2+2*NLAVectorNormalizationProgram.clock n+96+50:ℕ):ℝ)
    +29+(18*n*n:ℕ)+C*(adoptionEnvelope n 1+cofactorWeight n 1)

def directionsSlope (n : ℕ) : ℕ := 16*(256*n)^8*(32*n)
def amplitudeSlope (n : ℕ) : ℕ := 2+2^28*n^4
def advanceCoefficient (q R : ℕ) (be : UniformBackend) (C : ℝ) (n : ℕ) : ℝ :=
  abs (staticTime q R n C)+(directionsSlope n:ℝ)+abs (phaseCoefficient be n (amplitudeSlope n))+
  rootCoefficient n (frontierCoefficient q R n)

theorem advance_clock_bound {q R : ℕ} (be : UniformBackend) (C : ℝ) (p : Parameters) {amp bud front : ℕ}
    (a : (amp:ℝ)≤2+2^28*(p.n:ℝ)^4*(p.L:ℝ)) (b : bud≤2*amp) (f : front≤scanFrontCap p.n p.L (compactEnd p.n)) :
    advanceFixed q R C p+NLARootFirstIndividualPhase.clock be p.n amp bud+
        rootCharge p.n p.L (advanceFront q R p.n front)≤advanceCoefficient q R be C p.n*(p.L:ℝ)^8 := by
  have level:=p.level_positive
  have lpos : (1:ℝ)≤p.L:=by exact_mod_cast level
  have e1 : (1:ℝ)≤(p.L:ℝ)^8:=one_le_pow₀ lpos
  have e4 : (p.L:ℝ)^4≤(p.L:ℝ)^8:=pow_le_pow_right₀ lpos (by decide)
  have an : amp≤amplitudeSlope p.n*p.L:=by
    have aa : amp≤2+2^28*p.n^4*p.L:=by exact_mod_cast a
    unfold amplitudeSlope
    rw [Nat.add_mul]
    omega
  have ph:=phase_clock_quartic be (n:=p.n) (amplitudeSlope p.n) level an b
  have pp:=ph.trans (mul_le_mul (le_abs_self _) e4 (by positivity) (abs_nonneg _))
  have rt:=compact_root_charge (n:=p.n) (frontierCoefficient q R p.n) level (priced_front (q:=q) (R:=R) level f)
  have eq : advanceFixed q R C p=staticTime q R p.n C+(directionsSlope p.n:ℝ)*(p.L:ℝ)^8:=by
    simp only [advanceFixed,staticTime,directionsSlope,recurringBits]
    push_cast
    ring
  have cf : staticTime q R p.n C≤abs (staticTime q R p.n C)*(p.L:ℝ)^8:=(le_abs_self _).trans
    (le_mul_of_one_le_right (abs_nonneg _) e1)
  rw [eq]
  calc
    _ ≤ (abs (staticTime q R p.n C)*(p.L:ℝ)^8+(directionsSlope p.n:ℝ)*(p.L:ℝ)^8)+
        abs (phaseCoefficient be p.n (amplitudeSlope p.n))*(p.L:ℝ)^8+
        rootCoefficient p.n (frontierCoefficient q R p.n)*(p.L:ℝ)^8 := add_le_add (add_le_add (add_le_add cf le_rfl) pp) rt
    _ = _ := by unfold advanceCoefficient;ring

theorem extra_round_cost (n L : ℕ) (level : 1≤L) : extraRoundCost n L≤extraRoundCost n 1*L^8 := by
  let c:=12*compactEnd n+110+25+1000*(n+1)^2+1000*((n+1)^2+(n+1)*3)
  let m:=1000*(n+1)*(2048*n)
  have eq (k : ℕ) : extraRoundCost n k=c+m*k:=by
    unfold extraRoundCost scanCostCap scanDepthCap c m;ring
  have ll : L≤L^8:=by simpa only [pow_one] using Nat.pow_le_pow_right level (by decide : 1≤8)
  rw [eq,eq,Nat.mul_one]
  calc
    _ ≤ c*L+m*L := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ level) _
    _ = (c+m)*L := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ll
#print axioms advance_clock_bound
#print axioms extra_round_cost
end NLARootTerminalClock
end
