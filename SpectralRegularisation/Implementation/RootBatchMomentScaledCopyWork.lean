module

public import SpectralRegularisation.Implementation.RootBatchMomentIntegerCellWork
public import SpectralRegularisation.Implementation.OrdinaryComplexDotExecutionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation
/-- Read both source components before writing. The factor is an ordinary
real register: eight for a cached product, or 32 times the stored Gram mesh. -/
def scaledMomentCopy : Program := [
  .read 185220 185211 1,.read 185221 185212 2,
  .mul 185220 185220 192520 3,.mul 185221 185221 192520 4,
  .write 185214 185220 5,.write 185215 185221 6,.halt]
def afterScaledMomentCopy (a : MachineState) : MachineState :=
  {a with
    pc:=6,
    registers:=Function.update (Function.update a.registers
      185220 (a.memory (a.indices 185211)*a.registers 192520))
      185221 (a.memory (a.indices 185212)*a.registers 192520),
    memory:=Function.update (Function.update a.memory
      (a.indices 185214) (a.memory (a.indices 185211)*a.registers 192520))
      (a.indices 185215) (a.memory (a.indices 185212)*a.registers 192520)}
theorem scaled_moment_copy_execute (a : MachineState) (pc : a.pc=0) :
    execute scaledMomentCopy 6 a=some (afterScaledMomentCopy a) ∧
      Halted scaledMomentCopy (afterScaledMomentCopy a) := by
  constructor
  · simp [execute,step,scaledMomentCopy,afterScaledMomentCopy,pc]
    all_goals
      first |rfl |(funext k;by_cases h0:k=185220 <;>by_cases h1:k=185221 <;>simp_all)
  · rfl
theorem scaled_moment_copy_value (a : MachineState)
    (source : a.indices 185212=a.indices 185211+1)
    (destination : a.indices 185215=a.indices 185214+1) :
    NLAPolynomialDegree.readComplex (afterScaledMomentCopy a).memory (a.indices 185214) 0=
      (a.registers 192520:ℂ)*NLAPolynomialDegree.readComplex a.memory (a.indices 185211) 0 := by
  apply Complex.ext <;>
    simp [afterScaledMomentCopy,NLAPolynomialDegree.readComplex,source,destination,
      Complex.mul_re,Complex.mul_im,mul_comm]
theorem scaled_moment_copy_frames (a : MachineState) :
    (∀ x,x≠a.indices 185214 → x≠a.indices 185215 → (afterScaledMomentCopy a).memory x=a.memory x) ∧
      (afterScaledMomentCopy a).indices=a.indices ∧
      (∀ k,k≠185220 → k≠185221 → (afterScaledMomentCopy a).registers k=a.registers k) := by
  refine ⟨?_,rfl,?_⟩
  · intro x h0 h1
    simp [afterScaledMomentCopy,Function.update_of_ne h0,Function.update_of_ne h1]
  · intro k h0 h1
    simp [afterScaledMomentCopy,Function.update_of_ne h0,Function.update_of_ne h1]
#print axioms scaled_moment_copy_execute
#print axioms scaled_moment_copy_value
#print axioms scaled_moment_copy_frames
end NLARootBatch.MomentConstruction
end
