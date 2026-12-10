module

public import SpectralRegularisation.Implementation.ExternalUniformInverseBackendWork

@[expose] public section

/-! A cubic client of the previously checked, fixed ordinary raw-matrix
inverse backend. The original stronger exponent-below-119/50 endpoint is
reused with attribution; its code and proofs receive zero repeated credit.
Only cost monotonicity is new. An inverse, Gram matrix, pivot or execution
certificate is not a runtime input. IsUnit is a correctness condition on
the actual stored matrix, to be derived for the constructed eigenbasis by
the eventual spectral caller. The input matrix A of Theorem1.1 need not
be invertible. This component alone is not that theorem.
-/
noncomputable section
set_option autoImplicit false
namespace NLARootCubicInverseClient
open DeterministicSpectralRegularisation NLAExternalUniformInverseBackend

theorem standalone_exponent_mono (program : Program) (q R : ℕ) (ω ν C : ℝ)
    (hC : 0≤C) (hων : ω≤ν) (h : StandaloneSpec program q R ω C) :
    StandaloneSpec program q R ν C := by
  intro n a out s hpc hN hA hOut hUnit
  obtain ⟨ticks,final,hRun,hHalt,hPc,hTime,hLeft,hRight,hMem,hNat,hReal⟩:=
    h n a out s hpc hN hA hOut hUnit
  have hBase : (1:ℝ)≤((max 1 n:ℕ):ℝ) := by exact_mod_cast Nat.le_max_left 1 n
  have hPow:=Real.rpow_le_rpow_of_exponent_le hBase hων
  exact ⟨ticks,final,hRun,hHalt,hPc,hTime.trans (mul_le_mul_of_nonneg_left hPow hC),
    hLeft,hRight,hMem,hNat,hReal⟩

theorem caller_exponent_mono (program : Program) (q R : ℕ) (ω ν C : ℝ)
    (hC : 0≤C) (hων : ω≤ν) (h : CallerSpec program q R ω C) :
    CallerSpec program q R ν C := by
  intro before after stop n a out s hpc hN hA hOut hUnit
  obtain ⟨ticks,final,hRun,hFetch,hPc,hTime,hLeft,hRight,hMem,hNat,hReal⟩:=
    h before after stop n a out s hpc hN hA hOut hUnit
  have hBase : (1:ℝ)≤((max 1 n:ℕ):ℝ) := by exact_mod_cast Nat.le_max_left 1 n
  have hPow:=Real.rpow_le_rpow_of_exponent_le hBase hων
  exact ⟨ticks,final,hRun,hFetch,hPc,hTime.trans (mul_le_mul_of_nonneg_left hPow hC),
    hLeft,hRight,hMem,hNat,hReal⟩

theorem exists_fixed_inverse_program_cubic :
    ∃ (q R : ℕ) (C : ℝ) (program : Program),2≤q ∧ q*q≤R ∧ 0<C ∧
      StandaloneSpec program q R 3 C ∧ CallerSpec program q R 3 C := by
  obtain ⟨q,R,ω,C,program,hq,hRank,hTwo,hGap,hC,hStandalone,hCaller⟩:=
    exists_fixed_inverse_program_below_238
  have hThree : ω≤3 := by linarith
  exact ⟨q,R,C,program,hq,hRank,hC,
    standalone_exponent_mono program q R ω 3 C hC.le hThree hStandalone,
    caller_exponent_mono program q R ω 3 C hC.le hThree hCaller⟩

end NLARootCubicInverseClient
end
