module

public import SpectralRegularisation.Implementation.RootTerminalStaticFactorsWork
public import SpectralRegularisation.Implementation.RootTerminalAdvanceBudgetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
namespace NLARootTerminalClock
open NLARootLocalStagePotential NLARootTerminalContinuation NLARootIndividualReference NLARootGeneralGenerator

def fixedNatCoefficient (q R : ℕ) :=
  NLAIndividualAllocatedDirectionsProgram.headerAssignments.length+123000+pencilCoefficient+
    2*NLAIndividualComplexRankOneUpdateCode.coefficient q R

def fixedCoefficient (q R : ℕ) (C : ℝ) : ℝ :=
  (fixedNatCoefficient q R:ℝ)+47+abs C*(34*10^6)

theorem phase_free_clock (q R : ℕ) (C : ℝ) (p : Parameters) :
    fastAdvanceFixed q R C p ≤ fixedCoefficient q R C*((p.n:ℝ)+1)^2*(p.L:ℝ)^6 ∧
    staticTime q R p.n C ≤ fixedCoefficient q R C*((p.n:ℝ)+1)^2*(p.L:ℝ)^6 := by
  let n:=p.n
  let L:=p.L
  let area:=(n+1)^2*L^6
  let H:=NLAIndividualAllocatedDirectionsProgram.headerAssignments.length
  let U:=NLAIndividualComplexRankOneUpdateCode.coefficient q R
  have L1 : 1≤L:=p.level_positive
  have L6 : 1≤L^6:=one_le_pow₀ L1
  have oneN : 1≤(n+1)^2:=one_le_pow₀ (by omega)
  have square : (n+1)^2≤area:=Nat.le_mul_of_pos_right _ L6
  have one : 1≤area:=oneN.trans square
  have linear : n+1≤area:=(show n+1≤(n+1)^2 by nlinarith).trans square
  have a2 : (n+1)^2*L^2≤area:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right L1 (by decide : 2≤6))
  have a5 : (n+1)*L^5≤area:=Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_right L1 (by decide : 5≤6))
  have hH:=Nat.mul_le_mul_left (H+121000) a2
  have oldH:=Nat.le_mul_of_pos_right H one
  have hU:=Nat.mul_le_mul_left (2*U) square
  have pp : NLARootFirstIndividualPencil.clock n≤pencilCoefficient*((n+1)*L^5):=by simpa only [n,L,Nat.mul_assoc] using terminal_pencil_clock p
  have hP:=pp.trans (Nat.mul_le_mul_left pencilCoefficient a5)
  let core:=(H+121000)*(n+1)^2*L^2+80*(n+1)^2+17+NLARootFirstIndividualPencil.clock n+
    29+2*U*(n+1)^2+2*NLAVectorNormalizationProgram.clock n+96+50
  let old:=H+500*(n+1)^2+178*n+16+255+80*(n+1)^2+17+NLARootFirstIndividualPencil.clock n+
    29+2*U*(n+1)^2+2*NLAVectorNormalizationProgram.clock n+96+50
  have both : core≤fixedNatCoefficient q R*area ∧ old≤fixedNatCoefficient q R*area := by
    change core≤(H+123000+pencilCoefficient+2*U)*area ∧ old≤(H+123000+pencilCoefficient+2*U)*area
    change NLARootFirstIndividualPencil.clock n≤pencilCoefficient*area at hP
    dsimp only [core,old,NLAVectorNormalizationProgram.clock]
    constructor <;> nlinarith only [hH,oldH,hU,hP,square,linear,one]
  have width:=terminal_width_one p
  have we : 0≤adoptionEnvelope p.n 1+cofactorWeight p.n 1:=by
    have lg:=NLAFFTClientBatchedCoreArbitraryLogScale.logSix_ge_one p.n
    unfold adoptionEnvelope cofactorWeight
    positivity
  have cost:=mul_le_mul (le_abs_self C) width we (abs_nonneg C)
  have ac : (area:ℝ)=((p.n:ℝ)+1)^2*(p.L:ℝ)^6:=by simp [area,n,L]
  have ns : n*n≤area:=(show n*n≤(n+1)^2 by nlinarith).trans square
  have rarea : (1:ℝ)≤(area:ℝ):=by exact_mod_cast one
  have narea : (p.n:ℝ)*(p.n:ℝ)≤(area:ℝ):=by exact_mod_cast ns
  have v1:=(Nat.cast_le (α:=ℝ)).mpr both.1
  have v2:=(Nat.cast_le (α:=ℝ)).mpr both.2
  rw [ac] at rarea narea
  have pay (x : ℕ) (hx : (x:ℝ)≤((fixedNatCoefficient q R*area:ℕ):ℝ)) :
      (x:ℝ)+29+(18*p.n*p.n:ℕ)+C*(adoptionEnvelope p.n 1+cofactorWeight p.n 1) ≤
        fixedCoefficient q R C*((p.n:ℝ)+1)^2*(p.L:ℝ)^6 := by
    rw [Nat.cast_mul,ac] at hx
    unfold fixedCoefficient
    push_cast
    nlinarith only [hx,cost,rarea,narea]
  exact ⟨pay core v1,pay old v2⟩

#print axioms phase_free_clock
end NLARootTerminalClock
end
