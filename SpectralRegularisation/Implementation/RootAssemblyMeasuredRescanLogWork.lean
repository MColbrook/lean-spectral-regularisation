module

public import SpectralRegularisation.Implementation.RootTerminalCompactPlanWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget

/-- The measured pre-QR bill and any later additive cubic storage bill give a
single address logarithm, with its coefficient independent of the input. -/
theorem post_rescan_frontier_log (C A n L raw final:ℕ) (n1:1≤n) (logN:Nat.clog 2 (2*n)≤L)
    (pre:raw≤C*(n+1)^2*(L+1)) (post:final≤raw+A*(n+1)^3):
    Nat.clog 2 (final+1)≤(Nat.clog 2 (2*C+A+1)+3)*(L+1):=by
  let P:ℕ:=2^L
  have P1:1≤P:=Nat.one_le_iff_ne_zero.mpr (by dsimp only [P];positivity)
  have dimension:n+1≤P:=by
    have hh:2*n≤2^L:=(Nat.le_pow_clog (by decide : 1<2) (2*n)).trans (Nat.pow_le_pow_right (by decide) logN)
    dsimp only [P];omega
  have lp0:∀v:ℕ,v≤2^v:=by
    intro v
    induction v with
    | zero=>norm_num
    | succ v ih=>
      have positive:0<(2:ℕ)^v:=by positivity
      rw [pow_succ];omega
  have lp:L≤P:=lp0 L
  have bits:L+1≤2*P:=by omega
  have cube:1≤P^3:=Nat.one_le_iff_ne_zero.mpr (by positivity)
  have fit:final+1≤(2*C+A+1)*P^3:=by
    calc _ ≤C*(n+1)^2*(L+1)+A*(n+1)^3+1:=by omega
         _ ≤C*P^2*(2*P)+A*P^3+1:=by gcongr
         _ ≤_:=by ring_nf at cube ⊢;omega
  have binary:(2*C+A+1)*P^3≤2^(Nat.clog 2 (2*C+A+1)+3*L):=by
    calc _ ≤2^Nat.clog 2 (2*C+A+1)*(2^L)^3:=Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) (2*C+A+1))
         _ = _:=by rw [←pow_mul,←pow_add] <;> congr 1 <;> omega
  have h:=Nat.clog_le_of_le_pow (fit.trans binary)
  calc Nat.clog 2 (final+1) ≤ Nat.clog 2 (2*C+A+1)+3*L:=h
       _ ≤_:=by ring_nf;omega
end NLARootBatch.LocalTarget
end
