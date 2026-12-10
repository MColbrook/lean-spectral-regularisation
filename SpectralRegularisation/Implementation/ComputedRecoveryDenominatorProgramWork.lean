module

public import SpectralRegularisation.Implementation.BalancedRecoveryDepthCallerWork
public import SpectralRegularisation.Implementation.DyadicRecoveryPowerCallerWork

@[expose] public section

/-! A fixed prefix/callee composition: computed coefficient-error depth,
one charged jump, then the same ordinary denominator program. No K input
is required at the composite entry. Semantic execution is proved separately. -/
noncomputable section
set_option autoImplicit false
namespace NLAComputedRecoveryDenominatorProgram
open DeterministicSpectralRegularisation

def depthReturn : Instruction := .copy 0 0 49
def depthPrefix : Program := NLABalancedRecoveryDepthProgram.depthProgram.map
  (relocateInstruction 0 depthReturn)
def computedProgram (radix : ℕ) : Program :=
  embedProgram depthPrefix (NLADyadicRecoveryPowerProgram.rootProgram radix) [] .halt
def jumpState (s : MachineState) : MachineState := {s with pc:=49}

theorem depthPrefix_length : depthPrefix.length=49 := by
  simp [depthPrefix,NLABalancedRecoveryDepthProgram.depthProgram_length]

theorem as_depth_embed (radix : ℕ) :
    computedProgram radix=embedProgram [] NLABalancedRecoveryDepthProgram.depthProgram
      ((NLADyadicRecoveryPowerProgram.rootProgram radix).map (relocateInstruction 49 .halt)) depthReturn := by
  simp only [computedProgram,embedProgram,List.length_nil,List.nil_append,List.append_nil,depthPrefix_length]
  rfl

theorem depth_jump (radix : ℕ) (s : MachineState)
    (hHalt : Halted NLABalancedRecoveryDepthProgram.depthProgram s) :
    execute (computedProgram radix) 1 (relocateState 0 s)=some (jumpState s) := by
  have hFetch:=embedProgram_halt_target [] NLABalancedRecoveryDepthProgram.depthProgram
    ((NLADyadicRecoveryPowerProgram.rootProgram radix).map (relocateInstruction 49 .halt)) depthReturn s hHalt
  rw [←as_depth_embed radix] at hFetch
  simp only [List.length_nil,relocateState,Nat.zero_add] at hFetch
  simp [execute,step,hFetch,depthReturn,jumpState,relocateState]

theorem computedProgram_length (radix : ℕ) :
    (computedProgram radix).length=(NLADyadicRecoveryPowerProgram.rootProgram radix).length+49 := by
  simp [computedProgram,embedProgram,depthPrefix_length,Nat.add_comm]

end NLAComputedRecoveryDenominatorProgram
end
