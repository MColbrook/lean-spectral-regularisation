module

public import SpectralRegularisation.Implementation.RootAssemblyGrowingFullLogFactorizationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.FactoredPerturbation
open DeterministicSpectralRegularisation NLARootBatch.Log NLARootBatch.Log.Pack
theorem small_core_clock_bound (r l k n:ℕ) (rr:r≤k) (ll:l≤k) (kn:k≤n):
    smallCoreClock r l k≤400*(n+1)*(k+1)^2:=by
  have basic (a b c:ℕ) (ha:a≤n+1) (hb:b≤k+1) (hc:c≤k+1):a*b*c≤(n+1)*(k+1)^2:=by
    simpa [pow_two,Nat.mul_assoc] using Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  have rkk:=basic r k k (by omega) (by omega) (by omega)
  have rlk:=basic r l k (by omega) (by omega) (by omega)
  have r1:=basic r 1 1 (by omega) (by omega) (by omega)
  have rk:=basic r k 1 (by omega) (by omega) (by omega)
  have rl:=basic r l 1 (by omega) (by omega) (by omega)
  have kl:=basic k l 1 (by omega) (by omega) (by omega)
  have k1:=basic k 1 1 (by omega) (by omega) (by omega)
  have one:=basic 1 1 1 (by omega) (by omega) (by omega)
  unfold smallCoreClock NLAGeneralRectangularProductProgram.clock NLALocalIterationLowAdjointProgram.clock NLALocalIterationLowAdjointProgram.bodyBound
  nlinarith only [rkk,rlk,r1,rk,rl,kl,k1,one]

theorem record_factor_tariff (a:Arena) (r l:ℕ) (rr:r≤a.H) (ll:l≤a.H) (h:a.H≤a.N):
    18+1+(factorsClock a+11)+1+NLALocalIterationLowAdjointProgram.clock a.H a.N+
        4400*(a.N+1)*(a.H+1)^2+47+smallCoreClock r l a.H≤10000*(a.N+1)*(a.H+1)^2:=by
  have built:=factors_charge a h
  have core:=small_core_clock_bound r l a.H a.N rr ll h
  have raise:(a.N+1)*(a.H+1)≤(a.N+1)*(a.H+1)^2:=by
    apply Nat.mul_le_mul_left;simpa using (pow_le_pow_right₀ (show 1≤a.H+1 by omega) (by decide:1≤2))
  have adj:NLALocalIterationLowAdjointProgram.clock a.H a.N≤125*((a.N+1)*(a.H+1)):=by
    unfold NLALocalIterationLowAdjointProgram.clock NLALocalIterationLowAdjointProgram.bodyBound;nlinarith only [Nat.zero_le a.N,Nat.zero_le a.H,Nat.zero_le (a.N*a.H)]
  have one:1≤(a.N+1)*(a.H+1)^2:=one_le_mul_of_one_le_of_one_le (by omega) (one_le_pow₀ (by omega))
  nlinarith only [built,core,raise,adj,one]
end NLARootBatch.FactoredPerturbation
end
