module

public import SpectralRegularisation.Implementation.RootBatchLocalTargetsPhaseClockWork
public import SpectralRegularisation.Implementation.RootBatchRankActualMomentsToSharedCountWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLARootPhaseParameters
theorem whole_count_after_moments (n L τ M keys count : ℕ) (n1 : 1≤n)
    (logN:Nat.clog 2 (2*n)≤L)(width:M≤phaseK n+1)(tauUpper:(τ:ℝ)≤2*(n:ℝ)^(23/192:ℝ)):
    let m:=queryWidth (τ+14) M (taylorDepth τ n)
    count≤2000*(n+1)*(m+1+1)^2+15*n+5017*(n+1)*(Nat.clog 2 (n+1)+1)+42+7*keys →
    (count:ℝ)≤(18*localTargetPhaseConstant+10100+7*keys:ℕ)*(n:ℝ)^(1+545/576:ℝ)*((L:ℝ)+1)^2:=by
  intro m bill
  have pos:1≤m:=by dsimp only [m,queryWidth];omega
  have m3:m+1+1≤3*m:=by omega
  have n2:n+1≤2*n:=by omega
  have log:Nat.clog 2 (n+1)≤L:=(Nat.clog_mono_right 2 n2).trans logN
  have words:2000*(n+1)*(m+1+1)^2≤18*(2029*n*m^2):=by
    calc _ ≤ 2000*(2*n)*(3*m)^2:=by gcongr
         _ ≤ _:=by ring_nf;omega
  have localRate:(2029*(n:ℝ)*m^2)≤(localTargetPhaseConstant:ℝ)*(n:ℝ)^(1+545/576:ℝ)*((L:ℝ)+1)^2:=by
    simpa [m,queryWidth,mul_comm,mul_left_comm,mul_assoc] using original_local_targets_phase_clock n τ L M n1 width logN tauUpper
  have rest:15*n+5017*(n+1)*(Nat.clog 2 (n+1)+1)+42+7*keys≤(10100+7*keys)*n*(L+1):=by
    have part:5017*(n+1)*(Nat.clog 2 (n+1)+1)≤5017*(2*n)*(L+1):=by gcongr
    have reserve:42+7*keys≤(42+7*keys)*n:=by simpa only [mul_one] using Nat.mul_le_mul_left (42+7*keys) n1
    nlinarith only [part,reserve,Nat.zero_le (n*L),Nat.zero_le (keys*n*L)]
  have total:count≤18*(2029*n*m^2)+(10100+7*keys)*n*(L+1):=by omega
  have n1':(1:ℝ)≤n:=by exact_mod_cast n1
  have nBig:(n:ℝ)≤(n:ℝ)^(1+545/576:ℝ):=by
    calc (n:ℝ) = (n:ℝ)^(1:ℝ):=(Real.rpow_one _).symm
         _ ≤ _:=Real.rpow_le_rpow_of_exponent_le n1' (by norm_num)
  have tail:((10100+7*keys:ℕ):ℝ)*n*((L:ℝ)+1)≤((10100+7*keys:ℕ):ℝ)*(n:ℝ)^(1+545/576:ℝ)*((L:ℝ)+1)^2:=by
    gcongr
    nlinarith [sq_nonneg (L:ℝ),Nat.cast_nonneg (α:=ℝ) L]
  push_cast at tail ⊢
  have sum: (count:ℝ)≤18*(2029*(n:ℝ)*(m:ℝ)^2)+(10100+7*(keys:ℝ))*(n:ℝ)*((L:ℝ)+1):=by exact_mod_cast total
  nlinarith only [sum,tail,localRate]
end NLARootBatch.LocalTarget
end
