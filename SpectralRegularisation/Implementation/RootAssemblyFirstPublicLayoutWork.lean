module

public import SpectralRegularisation.Implementation.RootAssemblyFirstReturnWork
public import SpectralRegularisation.LiteralCandidateAssemblyInput
public import SpectralRegularisation.Implementation.RootFinalStoredOutputWork
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace NLARootAssemblyFirstPublicLayout

open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLALiteralMemoryShift NLAMatrixMemoryRefinement

/-- Translate the first selector's returned X, W and eigenvalue pointers to
physical addresses, preserve both actual return flags, and reserve space for
the public decoder. The original matrix stays in the protected input prefix. -/
def publish : List Assignment := [
  .literal 21 0,.literal 22 2,.literal 23 6,
  .add 16 0 (bank 120002),.add 17 0 (bank 120003),.add 18 0 (bank 120004),
  .add 28 21 (bank 114013),.add 29 21 (bank 120190),
  .add 0 30 21,.literal 15 2,.mul 24 0 0,.mul 25 24 23,.mul 26 0 22,
  .add 31 16 17,.add 31 31 18,.add 31 31 25,.add 31 31 26,.add 31 31 22]

def published (t : MachineState) : MachineState := run publish {t with pc:=0}

theorem published_values (t : MachineState) :
    let s:=published t
    s.indices 0=t.indices 30 ∧ s.indices 15=2 ∧ s.indices 16=t.indices 0+t.indices (bank 120002) ∧
    s.indices 17=t.indices 0+t.indices (bank 120003) ∧ s.indices 18=t.indices 0+t.indices (bank 120004) ∧
    s.indices 28=t.indices (bank 114013) ∧ s.indices 29=t.indices (bank 120190) ∧
    s.indices 31=s.indices 16+s.indices 17+s.indices 18+6*(s.indices 0*s.indices 0)+2*s.indices 0+2 ∧
    s.memory=t.memory := by
  intro s
  have hm : s.memory=t.memory := run_memory _ _
  simp [s,published,publish,run,applyAssignment,destination,value,Function.update,bank,Nat.mul_comm]

def sources (code : Program) : List Program :=
  [NLALiteralInputCopy.copyInputProgram,instructions 0 code,program publish]

def endPc (code : Program) : ℕ := ((sources code).map List.length).sum

def fixedProgram (code : Program) : Program := chainCode (sources code) 0 (endPc code)++[.halt]

theorem fixed_halted (c : Program) (s : MachineState) (hp : s.pc=endPc c) : Halted (fixedProgram c) s := by
  have h:=instruction_at_prefix (chainCode (sources c) 0 (endPc c)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,fixedProgram,hp,endPc] using h

theorem log_factor {n : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hd : 0 < δ) (hh : δ < 1/2) :
    1 ≤ (Real.log ((n:ℝ)/δ))^12 := by
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hc : Real.exp 1 ≤ (n:ℝ)/δ := by
    apply (le_div_iff₀ hd).mpr
    have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right h3 hd.le,hnr,hh]
  exact one_le_pow₀ ((Real.le_log_iff_exp_le (by positivity)).mpr hc)

theorem prefix_clock {n tc t : ℕ} {K δ : ℝ} (hn : 2 ≤ n) (hd : 0 < δ) (hh : δ < 1/2)
    (hc : tc ≤ 6*NLALiteralInputCopy.length n+17)
    (ht : (t:ℝ) ≤ K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12) :
    ((tc+1+(2*t+1+(publish.length+1+0)):ℕ):ℝ) ≤
      (2*K+100)*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hcopy : (tc:ℝ) ≤ 12*(n:ℝ)^2+29 := by
    have hn := hc
    unfold NLALiteralInputCopy.length at hn
    exact_mod_cast (show tc ≤ 12*n^2+29 by nlinarith)
  have h2 : (n:ℝ)^2 ≤ (n:ℝ)^3 := pow_le_pow_right₀ hn' (by decide)
  have h3 : 1 ≤ (n:ℝ)^3 := one_le_pow₀ hn'
  have aux : (tc:ℝ)+21 ≤ 100*(n:ℝ)^3 := by linarith
  have a := le_mul_of_one_le_right (show 0 ≤ 100*(n:ℝ)^3 by positivity) (log_factor hn hd hh)
  have hlen : publish.length=18 := rfl
  rw [hlen]
  push_cast
  linarith only [aux.trans a,ht]

end NLARootAssemblyFirstPublicLayout
end
