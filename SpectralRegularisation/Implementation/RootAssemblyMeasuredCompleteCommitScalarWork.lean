module

public import SpectralRegularisation.Implementation.RootAssemblyMeasuredRemainingCommitCostWork
public import SpectralRegularisation.Implementation.RootBatchAcceptedPanelPhaseClockWork
public import SpectralRegularisation.Implementation.RootAssemblyMeasuredSignedChoicePhaseClockWork

@[expose] public section
noncomputable section
namespace NLARootBatch.Gather
open NLARootPhaseParameters NLARootBatch.ExactHead NLARootLocalStagePotential NLARootIndividualReference NLARootBatch.ReferenceTransport NLARootBatch.LocalTarget NLAExternalUniformMatrixBackend
theorem remaining_history_clock (p:Parameters)(m r l k:ℕ)(hm:m≤p.n)(hr:r≤p.n)(hl:l≤p.n)(hk:k≤phaseK p.n):
    (remainingSignedTariff p m r l k:ℝ)≤(32*6561*(remainingSignedConstant:ℝ))*((p.n:ℝ)^(1+545/576:ℝ)+(p.n:ℝ)*m)*(p.L:ℝ)^11:=by
  let n:=p.n
  have n1:1≤n:=by have:=p.order;omega
  have K:(k+3)^3≤27*(phaseK n+1)^5:=by
    calc _ ≤(3*(phaseK n+1))^3:=by apply Nat.pow_le_pow_left;change k≤phaseK n at hk;omega
         _ =27*(phaseK n+1)^3:=by ring
         _ ≤_:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have raw:n*(k+3)^3≤27*(n*(phaseK n+1)^5):=by
    have H:=Nat.mul_le_mul_left n K;nlinarith only [H]
  have creal:(n:ℝ)*((k:ℝ)+3)^3≤27*((n:ℝ)*((phaseK n:ℝ)+1)^5):=by exact_mod_cast raw
  have exp:=cofactor_phase_power_balance n n1
  have hyp:(n:ℝ)*m+(n:ℝ)*((k:ℝ)+3)^3≤6561*((n:ℝ)^(1+545/576:ℝ)+(n:ℝ)*m):=by
    nlinarith only [creal, exp, mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) (Nat.cast_nonneg m (α:=ℝ))]
  have L1:(1:ℝ)≤p.L:=by exact_mod_cast p.level_positive
  have logcap:((p.L:ℝ)+1)^5≤32*(p.L:ℝ)^11:=by
    calc _ ≤(2*(p.L:ℝ))^5:=by gcongr;linarith
         _ =32*(p.L:ℝ)^5:=by ring
         _ ≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ L1 (by decide)) (by norm_num)
  have pay:=remaining_signed_tariff_nat p m r l k hm hr hl
  have natBill:(remainingSignedTariff p m r l k:ℝ)≤(remainingSignedConstant:ℝ)*((n:ℝ)*m+(n:ℝ)*((k:ℝ)+3)^3)*((p.L:ℝ)+1)^5:=by
    rw [mul_assoc];exact_mod_cast pay
  calc _ ≤ _:=natBill
       _ ≤ (remainingSignedConstant:ℝ)*(6561*((n:ℝ)^(1+545/576:ℝ)+(n:ℝ)*m))*(32*(p.L:ℝ)^11):=by gcongr
       _ = _:=by dsimp only [n];ring

def fullSignedCommitConstant (be:UniformBackend)(c:ℕ):ℝ:=
  32*6561*(remainingSignedConstant:ℝ)+4*(selectedPanelPhaseConstant (c+16):ℝ)+16*acceptedSignedConstant be

theorem full_signed_commit_constant_positive (be:UniformBackend)(c:ℕ):0<fullSignedCommitConstant be c:=by
  have h:=accepted_signed_constant_positive be;unfold fullSignedCommitConstant;positivity

theorem full_signed_commit_scalar (be:UniformBackend)(p:Parameters)(m r l k F c:ℕ)
    (mn:m≤p.n)(rn:r≤p.n)(ln:l≤p.n)(rk:r≤phaseK p.n+1)(lk:l≤phaseK p.n+1)(hk:k≤phaseK p.n)
    (digits:Nat.clog 2 (F+1)≤(c+16)*(p.L+1)):
    ((remainingSignedTariff p m r l k+selectedSignedPanelClock p.n p.L m r l F:ℕ):ℝ)+acceptedSignedConstant be*(p.n:ℝ)^(1+545/576:ℝ)*((p.L:ℝ)+1)^4≤
       fullSignedCommitConstant be c*((p.n:ℝ)^(1+545/576:ℝ)+(p.n:ℝ)*m)*(p.L:ℝ)^11:=by
  let X:ℝ:=(p.n:ℝ)^(1+545/576:ℝ)
  let Y:ℝ:=X+(p.n:ℝ)*m
  have x0:0≤X:=by dsimp [X];positivity
  have xy:X≤Y:=le_add_of_nonneg_right (by positivity)
  have hrem:=remaining_history_clock p m r l k mn rn ln hk
  have hpan:=selected_signed_panel_phase_clock_L11 p m r l F (c+16) mn rk lk digits
  have L1:(1:ℝ)≤p.L:=by exact_mod_cast p.level_positive
  have logcap:((p.L:ℝ)+1)^4≤16*(p.L:ℝ)^11:=by
    calc _ ≤(2*(p.L:ℝ))^4:=by gcongr;linarith
         _ =16*(p.L:ℝ)^4:=by ring
         _ ≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ L1 (by decide)) (by norm_num)
  have nonneg:0≤acceptedSignedConstant be:=(accepted_signed_constant_positive be).le
  have hch:acceptedSignedConstant be*X*((p.L:ℝ)+1)^4≤(16*acceptedSignedConstant be)*Y*(p.L:ℝ)^11:=by
    calc _ ≤acceptedSignedConstant be*Y*(16*(p.L:ℝ)^11):=by gcongr
         _ =_:=by ring
  change _ ≤ (32*6561*(remainingSignedConstant:ℝ))*Y*(p.L:ℝ)^11 at hrem
  change _ ≤ (4*(selectedPanelPhaseConstant (c+16):ℝ))*Y*(p.L:ℝ)^11 at hpan
  change _ + acceptedSignedConstant be*X*((p.L:ℝ)+1)^4 ≤ fullSignedCommitConstant be c*Y*(p.L:ℝ)^11
  rw [Nat.cast_add];unfold fullSignedCommitConstant;linarith only [hrem,hpan,hch]
end NLARootBatch.Gather
end
