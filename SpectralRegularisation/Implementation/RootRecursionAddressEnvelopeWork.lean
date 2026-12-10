module

public import SpectralRegularisation.Implementation.RootRecursionPrecisionEnvelopeWork
public import SpectralRegularisation.Implementation.HighDerivativeSetupWork
public import SpectralRegularisation.Implementation.RootOuterAllocationWork
public import SpectralRegularisation.Implementation.RootFactorNormalizationExecutionWork

@[expose] public section

/-! Exact affine allocation identities and a proof-only pathwise cap. The
step premise must be proved for every actual factor-recovery frontier before
this becomes a whole recursive address theorem. No allocation/profile oracle
or global machine time bound is supplied by this file. Existing clog bounds,
derivative setup, query layout and normalization code are attributed reuse. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursionAddressEnvelope
open NLARootRecursionPrecisionEnvelope

def arenaCap (q growth initial beta level : ℕ) : ℕ :=
  (initial+1)*growth^level*q^(beta*level^2)

theorem initial_cap (q growth initial beta : ℕ) : arenaCap q growth initial beta 0=initial+1 := by
  simp [arenaCap]

theorem cap_positive (q growth initial beta level : ℕ) (hq : 0<q) (hg : 0<growth) :
    0<arenaCap q growth initial beta level := by
  dsimp only [arenaCap]
  positivity

theorem cap_monotone (q growth initial beta i j : ℕ)
    (hq : 1≤q) (hg : 1≤growth) (hij : i≤j) :
    arenaCap q growth initial beta i≤arenaCap q growth initial beta j := by
  have hp : growth^i≤growth^j := by gcongr
  have he : beta*i^2≤beta*j^2 := by
    have h:=Nat.mul_le_mul hij hij
    have h':=Nat.mul_le_mul_left beta h
    simpa only [pow_two] using h'
  have hqPow : q^(beta*i^2)≤q^(beta*j^2) := by gcongr
  dsimp only [arenaCap]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left (initial+1) hp) hqPow

theorem step_cap (q growth initial beta level parent child : ℕ)
    (hq : 1≤q) (hParent : parent+1≤arenaCap q growth initial beta level)
    (hStep : child+1≤growth*q^(beta*level)*(parent+1)) :
    child+1≤arenaCap q growth initial beta (level+1) := by
  have hExp : beta*level^2+beta*level≤beta*(level+1)^2 := by nlinarith
  have hPow : q^(beta*level^2+beta*level)≤q^(beta*(level+1)^2) := by gcongr
  calc
    _ ≤ growth*q^(beta*level)*(parent+1) := hStep
    _ ≤ growth*q^(beta*level)*arenaCap q growth initial beta level :=
      Nat.mul_le_mul_left _ hParent
    _ = (initial+1)*growth^(level+1)*q^(beta*level^2+beta*level) := by
      simp only [arenaCap,pow_succ,pow_add]
      ring
    _ ≤ arenaCap q growth initial beta (level+1) := Nat.mul_le_mul_left _ hPow

theorem cap_clog (q growth initial beta level : ℕ) :
    Nat.clog 2 (arenaCap q growth initial beta level)≤
      Nat.clog 2 (initial+1)+level*Nat.clog 2 growth+beta*level^2*Nat.clog 2 q := by
  have h1:=clog_product ((initial+1)*growth^level) (q^(beta*level^2))
  have h2:=clog_product (initial+1) (growth^level)
  have h3:=clog_power growth level
  have h4:=clog_power q (beta*level^2)
  dsimp only [arenaCap]
  omega

theorem decoded_word_clog (q growth initial beta level word : ℕ)
    (hWord : word+1≤arenaCap q growth initial beta level) :
    Nat.clog 2 (word+9)≤Nat.clog 2 (initial+1)+level*Nat.clog 2 growth+
      beta*level^2*Nat.clog 2 q+4 := by
  have hw : word+9≤16*arenaCap q growth initial beta level := by omega
  have h1:=Nat.clog_mono_right 2 hw
  have h2:=clog_product 16 (arenaCap q growth initial beta level)
  have h16 : Nat.clog 2 16≤4 := Nat.clog_le_of_le_pow (by norm_num)
  have h3:=cap_clog q growth initial beta level
  omega

def derivativeArena (m parent : ℕ) : ℕ := NLAHighDerivativeSetup.workspaceEnd m (parent+2*m)+18

theorem derivative_arena_formula (m parent : ℕ) : derivativeArena m parent=parent+8*m+24 := by
  dsimp only [derivativeArena,NLAHighDerivativeSetup.workspaceEnd]
  ring

theorem derivative_query_upper (m d parent : ℕ) (hd : d≤m) :
    derivativeArena m parent+2*d+4*d*(d+1)≤parent+32*(m+1)^2 := by
  rw [derivative_arena_formula]
  have hMul:=Nat.mul_le_mul hd (show d+1≤m+1 by omega)
  nlinarith only [hMul,hd]

theorem query_factor_arena_formula (m bits arena : ℕ) :
    NLALargeAnnulusOuterHeadUpper.memoryEnd 4 m bits arena=
      2*arena+280*m+Nat.clog 2 (bits+9)+279 := by
  rw [NLALargeAnnulusOuterHeadUpper.memoryEnd,NLARootOuterAllocation.query_workspace_formula]
  ring

theorem normalization_arena_formula (m k front : ℕ) (hk : k≤m) :
    NLARootFactorNormalization.childArena 4 m k front=front+278*m+574 := by
  dsimp only [NLARootFactorNormalization.childArena,NLARootFactorNormalization.outerSource,
    NLARootFactorNormalization.innerSource,NLARootCirclePreparationProgram.workspaceEnd]
  have hkm : k+(m-k)=m := Nat.add_sub_of_le hk
  omega

end NLARootRecursionAddressEnvelope
end
