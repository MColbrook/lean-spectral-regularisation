module

public import SpectralRegularisation.Implementation.RootPaperDyadicRadiusMathWork
public import SpectralRegularisation.Implementation.RootPaperDyadicRadiusProgramWork

@[expose] public section

/-! Actual scalar states for the fixed19-instruction radius program.
The least halving count specifies the output only; it is never supplied
to the machine, whose sole loop guard is the actual squared comparison. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPaperDyadicRadius
open DeterministicSpectralRegularisation

structure Result (initial final : MachineState) : Prop where
  memory : final.memory=initial.memory
  indices : ∀ i,i≠107701 → i≠107702 → final.indices i=initial.indices i
  reals : ∀ i,i < 106180 ∨ 106190 ≤ i → final.registers i=initial.registers i
  threshold_value : final.registers 106189=threshold initial
  count_value : final.indices 107701=halvingCount (threshold initial)
  radius_value : final.registers 106180=(1/2:ℝ)^(final.indices 107701)
  radius_zpow : final.registers 106180=(2:ℝ)^(-(final.indices 107701:ℤ))
  positive : 0 < final.registers 106180
  lt_one : final.registers 106180 < 1
  feasible : (final.registers 106180)^2 ≤ threshold initial
  next_failure : threshold initial < (2*final.registers 106180)^2
  minimal : ∀ k,k < final.indices 107701 → threshold initial < ((1/2:ℝ)^k)^2
  largest_dyadic : ∀ j : ℤ,((2:ℝ)^j)^2 ≤ threshold initial →
    (2:ℝ)^j ≤ final.registers 106180

def prepared (s : MachineState) : MachineState :=
  {s with
    pc:=14
    registers:=Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update (Function.update s.registers
          106181 (s.indices 0:ℝ)) 106182 (s.indices 107700:ℝ))
          106183 (s.indices 91010:ℝ)) 106184 1099511627776)
          106185 ((s.registers 90000)^2)) 106186 ((s.indices 0:ℝ)^2))
          106187 (1099511627776*(s.indices 0:ℝ)^2)) 106187 (denominator s))
          106188 ((s.registers 90000)^2*(s.indices 107700:ℝ))) 106189 (threshold s))
          106181 (1/2)) 106180 1
    indices:=Function.update (Function.update s.indices 107701 0) 107702 1}

def loopNext (s : MachineState) : MachineState :=
  {s with
    pc:=14
    registers:=Function.update (Function.update s.registers
      106182 ((s.registers 106180)^2)) 106180 (s.registers 106180*s.registers 106181)
    indices:=Function.update s.indices 107701 (s.indices 107701+s.indices 107702)}

def stopped (s : MachineState) : MachineState :=
  {s with pc:=18,registers:=Function.update s.registers 106182 ((s.registers 106180)^2)}

structure Ready (initial : MachineState) (k : ℕ) (state : MachineState) : Prop where
  pc : state.pc=14
  memory : state.memory=initial.memory
  indices : ∀ i,i≠107701 → i≠107702 → state.indices i=initial.indices i
  reals : ∀ i,i < 106180 ∨ 106190 ≤ i → state.registers i=initial.registers i
  count : state.indices 107701=k
  one : state.indices 107702=1
  half : state.registers 106181=1/2
  threshold : state.registers 106189=threshold initial
  radius : state.registers 106180=(1/2:ℝ)^k

end NLARootPaperDyadicRadius
end
