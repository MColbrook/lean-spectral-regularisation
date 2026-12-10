module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetBoundedSizeWork
public import SpectralRegularisation.Implementation.RootBatchAtlasAddressLogBoundsWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction

theorem physical_workspace_digits (B n M L c:ℕ) (mn:M≤n)
    (logN:Nat.clog 2 (2*n)≤L) (baseLog:Nat.clog 2 (B+1)≤c*(L+1)) :
    let τ:=spatialCutoff n
    let T:=τ+14
    let s:=taylorDepth τ n
    let U:=(T+1)*(n+1)*(M+1)*(s+1)
    Nat.clog 2 (B+50000000*U^3+1)≤(c+81)*(L+1):=by
  intro τ T s U
  let P:ℕ:=2^L
  have P1:1≤P:=by dsimp only [P];exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have np:n≤P:=by
    have h:2*n≤2^L:=(Nat.le_pow_clog (by decide : 1<2) (2*n)).trans (Nat.pow_le_pow_right (by decide) logN)
    dsimp only [P];omega
  have lp0:∀v:ℕ,v≤2^v:=by
    intro v
    induction v with
    | zero=>norm_num
    | succ v ih=>
      have positive:0<(2:ℕ)^v:=by positivity
      rw [pow_succ];omega
  have lp:L≤P:=lp0 L
  have tp:τ≤P:=Nat.pow_le_pow_right (by decide) ((tau_exponent_cost n).trans logN)
  have sp:s+1≤4096*P:=by
    dsimp only [s,taylorDepth];omega
  have lev:T+1≤16*P:=by dsimp only [T];omega
  have dim:n+1≤2*P:=by omega
  have width:M+1≤2*P:=by omega
  have umax:U≤2^(4*L+18):=by
    calc U≤(16*P)*(2*P)*(2*P)*(4096*P):=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lev dim) width) sp
         _ = 2^(4*L+18):=by dsimp only [P];rw [pow_add,Nat.mul_comm 4 L,pow_mul];norm_num;ring
  have cap:50000000*U^3≤2^(12*L+80):=by
    calc _ ≤2^26*(2^(4*L+18))^3:=by gcongr;norm_num
         _ = 2^(12*L+80):=by rw [←pow_mul,←pow_add];congr 1;omega
  let E:ℕ:=2^(12*L+80)
  have E1:1≤E:=by dsimp only [E];exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have top1:B+1≤(B+1)*E:=by simpa using Nat.mul_le_mul_left (B+1) E1
  have top2:E≤(B+1)*E:=by simpa using Nat.mul_le_mul_right E (Nat.succ_le_succ (Nat.zero_le B))
  change 50000000*U^3≤E at cap
  have product:B+50000000*U^3+1 ≤ (B+1)*(E*2):=by
    rw [←Nat.mul_assoc];omega
  have binary:(B+1)*(E*2)≤2^(Nat.clog 2 (B+1)+12*L+81):=by
    calc _ ≤2^Nat.clog 2 (B+1)*(E*2):=Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) (B+1))
         _ = _:=by dsimp only [E];rw [←pow_succ,←pow_add] <;> congr 1 <;> omega
  have bill:=Nat.clog_le_of_le_pow (product.trans binary)
  calc Nat.clog 2 (B+50000000*U^3+1) ≤ Nat.clog 2 (B+1)+12*L+81:=bill
       _ ≤ (c+81)*(L+1):=by nlinarith only [baseLog,Nat.zero_le L]
end NLARootBatch.LocalTarget
end
