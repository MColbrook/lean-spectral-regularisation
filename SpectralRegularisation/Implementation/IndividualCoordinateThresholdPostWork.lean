module

public import SpectralRegularisation.Implementation.IndividualCoordinateThresholdProgramWork
public import SpectralRegularisation.Implementation.IndividualCoordinateThresholdMathWork

@[expose] public section

/-! Exact guarded field computation of the threshold after the scan. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualCoordinateThreshold
open DeterministicSpectralRegularisation

def postDenominator (s : MachineState) : ℝ :=
  ((((s.indices 110000:ℝ)*(s.indices 110000:ℝ))*(s.indices 110000:ℝ))*100)*(s.registers 0+1)

def thresholdPost (s : MachineState) : MachineState :=
  let n:ℝ:=s.indices 110000
  let regs:=Function.update s.registers 1 1
  let regs:=Function.update regs 0 (s.registers 0+1)
  let regs:=Function.update regs 2 n
  let regs:=Function.update regs 3 (n*n)
  let regs:=Function.update regs 3 (n*n*n)
  let regs:=Function.update regs 4 100
  let regs:=Function.update regs 3 (n*n*n*100)
  let regs:=Function.update regs 3 (postDenominator s)
  let regs:=Function.update regs 190 (1/postDenominator s)
  {s with pc:=27,registers:=regs}

theorem threshold_post (s : MachineState) (hp : s.pc=18)
    (hn : 1 ≤ s.indices 110000) (hSum : 0 ≤ s.registers 0) :
    execute thresholdProgram 9 s=some (thresholdPost s) := by
  have hnNat : s.indices 110000≠0 := by omega
  have hSumNe : s.registers 0+1≠0 := ne_of_gt (by linarith only [hSum])
  simp [execute,step,thresholdProgram,hp,thresholdPost,postDenominator,hnNat,hSumNe]

theorem thresholdPost_value (s : MachineState) :
    (thresholdPost s).registers 190=1/postDenominator s := by
  simp [thresholdPost]

theorem thresholdPost_real_frame (s : MachineState) (r : ℕ)
    (h0 : r≠0) (h1 : r≠1) (h2 : r≠2) (h3 : r≠3) (h4 : r≠4) (h190 : r≠190) :
    (thresholdPost s).registers r=s.registers r := by
  simp [thresholdPost,Function.update_of_ne h0,Function.update_of_ne h1,Function.update_of_ne h2,
    Function.update_of_ne h3,Function.update_of_ne h4,Function.update_of_ne h190]

end NLAIndividualCoordinateThreshold
end
