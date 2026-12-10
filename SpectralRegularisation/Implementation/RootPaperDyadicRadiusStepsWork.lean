module

public import SpectralRegularisation.Implementation.RootPaperDyadicRadiusDataWork

@[expose] public section

/-! The fixed scalar setup, four actual halving instructions and two
stopping instructions execute literally. Divisions are guarded by the
positive denominator; all other operations are the approved17 opcodes. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPaperDyadicRadius
open DeterministicSpectralRegularisation

theorem prepare_execute (initial : MachineState) (hp : initial.pc=0)
    (hn : 1 ≤ initial.indices 0) (hL : 1 ≤ initial.indices 91010) :
    execute radiusProgram 14 initial=some (prepared initial) := by
  classical
  have hPow : (2:ℝ)^40=(1099511627776:ℝ) := by norm_num
  have hD : (1099511627776:ℝ)*(initial.indices 0:ℝ)*(initial.indices 0:ℝ)*(initial.indices 91010:ℝ)≠0 := by
    have h:denominator initial≠0 := (denominator_positive initial hn hL).ne'
    simpa only [denominator,hPow,pow_two,mul_assoc] using h
  simp only [mul_assoc] at hD
  simp [execute,step,radiusProgram,hp,prepared,denominator,threshold,hPow,pow_two,mul_assoc,hD]

theorem loop_execute {initial state : MachineState} {k : ℕ} (h : Ready initial k state)
    (hGuard : threshold initial < ((1/2:ℝ)^k)^2) :
    execute radiusProgram 4 state=some (loopNext state) := by
  classical
  simp only [pow_two,one_div,inv_pow] at hGuard
  simp [execute,step,radiusProgram,h.pc,h.threshold,h.radius,hGuard,loopNext,pow_two]

theorem stop_execute {initial state : MachineState} {k : ℕ} (h : Ready initial k state)
    (hStop : ((1/2:ℝ)^k)^2 ≤ threshold initial) :
    execute radiusProgram 2 state=some (stopped state) := by
  classical
  simp only [pow_two,one_div,inv_pow] at hStop
  simp [execute,step,radiusProgram,h.pc,h.threshold,h.radius,not_lt_of_ge hStop,stopped,pow_two]

theorem stopped_halted (state : MachineState) : Halted radiusProgram (stopped state) := rfl

end NLARootPaperDyadicRadius
end
