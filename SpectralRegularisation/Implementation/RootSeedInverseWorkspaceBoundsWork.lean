module

public import SpectralRegularisation.Implementation.UniformGramInverseRuntimeWork

@[expose] public section

/-! A polynomial upper bound on the exact inverse workspace frontier.
This is a natural-address inequality only. It neither changes the inverse
program nor replaces its exact memory frame. The scheme parameters are fixed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedInverseWorkspace
open DeterministicSpectralRegularisation

def workspaceCoefficient (q R : ℕ) : ℕ :=
  100+16*NLAPositiveInverseLayout.arenaCoefficient q R+100*q*q+3*(R*q*q)

def workspaceCap (q R n a out : ℕ) : ℕ :=
  NLAUniformGramInverseRootSetup.freshBase n a out+
    workspaceCoefficient q R*(n+1)^2

theorem clog_le_self (q n : ℕ) (hq : 2 ≤ q) : Nat.clog q n ≤ n := by
  apply Nat.clog_le_of_le_pow
  calc
    n ≤ 2^n := (Nat.lt_two_pow_self : n < 2^n).le
    _ ≤ q^n := Nat.pow_le_pow_left hq n

theorem padding_le_mul (q n : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n) :
    q^(Nat.clog q n) ≤ q*n := by
  have hp : 0 < Nat.clog q n := Nat.clog_pos (by omega) (by omega)
  have hb := Nat.pow_pred_clog_lt_self (by omega : 1 < q) (by omega : 1 < n)
  have he : Nat.clog q n=(Nat.clog q n-1)+1 := by omega
  rw [he,pow_succ]
  have hpred : q^(Nat.clog q n-1) < n := by simpa only [Nat.pred_eq_sub_one] using hb
  nlinarith

theorem dyadic_capacity_bound (n : ℕ) (hn : 2 ≤ n) :
    2^(Nat.clog 2 n) ≤ 2*n ∧ n ≤ 2^(Nat.clog 2 n) :=
  ⟨padding_le_mul 2 n (by decide) hn,Nat.le_pow_clog (by decide) n⟩

theorem matrix_workspace_bound (q R N a b out B : ℕ)
    (hq : 2 ≤ q) (hN : 2 ≤ N)
    (ha : a+2*N*N ≤ B) (hb : b+2*N*N ≤ B) (ho : out+2*N*N ≤ B) :
    NLAUniformMatrixRoot.workspaceEnd q R N a b out ≤
      B+3*(R*q*q)+16*(q*N)*(q*N)+3*N := by
  have hraw : NLAMatrixRootSetup.rawEnd N a b out ≤ B := by
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨ha,hb⟩,ho⟩
  have hpad := padding_le_mul q N hq hN
  have hsq := Nat.mul_le_mul hpad hpad
  have hlog := clog_le_self q N hq
  unfold NLAUniformMatrixRoot.workspaceEnd
  nlinarith

theorem inverse_workspace_bound (q R n a out : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n) :
    NLAUniformGramInverseRoot.workspaceEnd q R n a out ≤ workspaceCap q R n a out := by
  let N := 2^(Nat.clog 2 n)
  let F := NLAUniformGramInverseRootSetup.freshBase n a out
  let A := NLAPositiveInverseLayout.arenaCoefficient q R
  let B := F+(8+2*A)*N*N+3*Nat.clog 2 n
  have hdim : n ≤ N := (dyadic_capacity_bound n hn).2
  have hN : 2 ≤ N := hn.trans hdim
  have hA : 128 ≤ A := NLAPositiveInverseLayout.arenaCoefficient_ge q R
  have hg : NLAUniformGramInversePreparation.gramEnd q R n N a out ≤
      B+3*(R*q*q)+16*(q*N)*(q*N)+3*N := by
    apply matrix_workspace_bound q R N _ _ _ B hq hN
    all_goals dsimp [NLAUniformGramInverseRootSetup.transposeBase,
      NLAUniformGramInverseRootSetup.gramBase,B,F,A,NLAPositiveInverseLayout.arenaCoefficient]
    all_goals ring_nf
    all_goals omega
  have hr : NLAUniformGramInverseRecovery.recoveryEnd q R n N (Nat.clog 2 n) a out ≤
      B+3*(R*q*q)+16*(q*N)*(q*N)+3*N := by
    apply matrix_workspace_bound q R N _ _ _ B hq hN
    all_goals dsimp [NLAUniformGramInverseRootSetup.transposeBase,
      NLAUniformGramInverseRootSetup.gramBase,NLAUniformGramInverseRootSetup.recoveryBase,
      NLAUniformGramInverseRootSetup.rootStack,NLAPositiveInverseLayout.arenaEnd,
      NLAPositiveInverseLayout.output,NLAPositiveInverseLayout.slot,B,F,A,NLAPositiveInverseLayout.arenaCoefficient]
    all_goals ring_nf
    all_goals omega
  have hfull : NLAUniformGramInverseRoot.workspaceEnd q R n a out ≤
      B+3*(R*q*q)+16*(q*N)*(q*N)+3*N := Nat.max_le.mpr ⟨hg,hr⟩
  have hsmall : N ≤ 2*n := (dyadic_capacity_bound n hn).1
  have hsq : N*N ≤ 4*(n*n) := by nlinarith [Nat.mul_le_mul hsmall hsmall]
  have hqSq : (q*N)*(q*N) ≤ 4*q*q*(n*n) := by
    calc
      _ = q*q*(N*N) := by ring
      _ ≤ q*q*(4*(n*n)) := Nat.mul_le_mul_left _ hsq
      _ = _ := by ring
  have hlog : Nat.clog 2 n ≤ n := clog_le_self 2 n (by decide)
  calc
    _ ≤ B+3*(R*q*q)+16*(q*N)*(q*N)+3*N := hfull
    _ ≤ F+(8+2*A)*(4*(n*n))+3*n+3*(R*q*q)+16*(4*q*q*(n*n))+6*n := by
      have hm := Nat.mul_le_mul_left (8+2*A) hsq
      dsimp [B]
      nlinarith
    _ ≤ workspaceCap q R n a out := by
      dsimp [workspaceCap,workspaceCoefficient,F,A]
      ring_nf
      omega

end NLARootSeedInverseWorkspace
end
