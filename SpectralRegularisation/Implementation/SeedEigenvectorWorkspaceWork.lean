module

public import SpectralRegularisation.Implementation.ExternalUniformMatrixBackendWork

@[expose] public section

/-! Exact natural workspace envelope and cubic absorption for the reused
matrix backend and the existing complex binary-power kernel. All padding
and logarithm expressions occur only in proofs of finite charged work. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedEigenvectorWorkspace
open DeterministicSpectralRegularisation NLAUniformMatrixRoot NLAMatrixRootSetup

def workspaceFactor (q R : ℕ) : ℕ := 3*(R*q*q)+16*q*q+3

theorem padded_bound (q n : ℕ) (hq : 2 ≤ q) :
    q^(Nat.clog q n) ≤ q*(n+1) := by
  have hp : q^(Nat.clog q n) < q*max 1 n := by
    simpa only [NLAFixedRankMatrixRecursion.paddedOrder] using
      NLAFixedRankMatrixRecursion.paddedOrder_lt q n hq
  exact hp.le.trans (Nat.mul_le_mul_left q (by omega))

theorem clog_bound (q n : ℕ) (hq : 2 ≤ q) : Nat.clog q n ≤ n := by
  have hp : n ≤ q^n := (Nat.lt_pow_self (by omega : 1 < q) : n < q^n).le
  exact Nat.clog_le_of_le_pow hp

theorem workspace_overhead_bound (q R n : ℕ) (hq : 2 ≤ q) :
    3*(R*q*q)+16*(q^(Nat.clog q n))*(q^(Nat.clog q n))+3*Nat.clog q n ≤
      workspaceFactor q R*(n+1)*(n+1) := by
  have hp:=Nat.mul_self_le_mul_self (padded_bound q n hq)
  have hl:=clog_bound q n hq
  have hu : 1 ≤ (n+1)*(n+1) := by
    have hpos : 0 < (n+1)*(n+1) := by positivity
    omega
  have hc:=Nat.mul_le_mul_left (3*(R*q*q)) hu
  have hn : n ≤ (n+1)*(n+1) := by nlinarith
  have hlog:=Nat.mul_le_mul_left 3 (hl.trans hn)
  unfold workspaceFactor
  nlinarith

theorem rawEnd_eq (n a b output : ℕ)
    (ha : a+2*n*n ≤ output) (hb : b+2*n*n ≤ output) :
    rawEnd n a b output=output+2*n*n := by
  unfold rawEnd
  omega

theorem workspaceEnd_le (q R n a b output : ℕ) (hq : 2 ≤ q)
    (ha : a+2*n*n ≤ output) (hb : b+2*n*n ≤ output) :
    workspaceEnd q R n a b output ≤
      output+2*n*n+workspaceFactor q R*(n+1)*(n+1) := by
  unfold workspaceEnd
  rw [rawEnd_eq n a b output ha hb]
  have h:=workspace_overhead_bound q R n hq
  omega

theorem power_clock_le (n i : ℕ) (hi : i < n) :
    22*Nat.clog 2 ((n-1-i)+1)+12 ≤ 22*n+12 := by
  have hp : (n-1-i)+1 ≤ 2^((n-1-i)+1) :=
    (Nat.lt_pow_self (by decide : 1 < 2) : (n-1-i)+1 < 2^((n-1-i)+1)).le
  have hc:=Nat.clog_le_of_le_pow hp
  omega

end NLASeedEigenvectorWorkspace
end
