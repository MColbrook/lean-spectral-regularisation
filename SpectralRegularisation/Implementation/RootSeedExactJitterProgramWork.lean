module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.ScalarIntegerPowerWork

@[expose] public section

/-! Exact tiny jitter by the previously checked binary integer-power program.
The dimension and dyadic count are actual natural-register inputs. There is
no logarithm, real-to-natural conversion, exponentiation opcode, or assumed
power table. Attribution: ScalarIntegerPowerWork and NaturalIndexCodeWork
are reused without additional credit for their proofs. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedExactJitter
open DeterministicSpectralRegularisation NLANaturalIndexCode

def exponent (s : MachineState) : ℕ := 64*(s.indices 91000)^2*(s.indices 91010+1)

def parameters : List Assignment := [
  .literal 93190 0,.literal 93191 1,.literal 93192 64,
  .add 93100 91010 93191,.mul 93101 91000 91000,
  .mul 93102 93101 93100,.mul 93103 93192 93102]

def realPrefix : Program := [.indexToReal 0 93103 8,.literal 5 (1/2) 9]
def inputPrefix : Program := code parameters 0 ++ realPrefix
def after : Program := [.indexAdd 0 91000 93190 32,.halt]
def jitterProgram : Program :=
  embedProgram inputPrefix NLAScalarIntegerPower.powerProgram after (.copy 190 4 31)

def realReady (s : MachineState) : MachineState :=
  {s with
    pc := 9
    registers := Function.update (Function.update s.registers 0 (s.indices 93103:ℝ)) 5 (1/2)}

def returned (s : MachineState) : MachineState :=
  {s with
    pc := 32
    indices := Function.update s.indices 0 (s.indices 91000+s.indices 93190)
    registers := Function.update s.registers 190 (s.registers 4)}

theorem inputPrefix_length : inputPrefix.length=9 := rfl
theorem jitterProgram_length : jitterProgram.length=33 := rfl

theorem parameters_values (s : MachineState) :
    (run parameters s).indices 93103=exponent s ∧
      (run parameters s).indices 93190=0 ∧
      (run parameters s).indices 91000=s.indices 91000 ∧
      (run parameters s).indices 91010=s.indices 91010 := by
  simp [parameters,run,applyAssignment,value,destination,exponent,pow_two,Nat.mul_assoc]

theorem parameters_execute (s : MachineState) (hp : s.pc=0) :
    execute jitterProgram 7 s=some (run parameters s) := by
  have h := code_execute parameters []
    (realPrefix ++ NLAScalarIntegerPower.powerProgram.map
      (relocateInstruction 9 (.copy 190 4 31)) ++ after) s hp
  simpa only [List.nil_append,List.length_nil,parameters,List.length_cons,List.length_nil,
    inputPrefix,realPrefix,jitterProgram,embedProgram,List.append_assoc,
    List.length_append,code_length] using h

theorem real_setup_execute (s : MachineState) (hp : s.pc=7) :
    execute jitterProgram 2 s=some (realReady s) := by
  simp [execute,step,jitterProgram,embedProgram,inputPrefix,code,parameters,
    realPrefix,instruction,hp,realReady]

theorem returned_execute (s : MachineState) (hp : s.pc=30) :
    execute jitterProgram 2 s=some (returned s) := by
  simp [execute,step,jitterProgram,embedProgram,inputPrefix,code,parameters,realPrefix,
    instruction,NLAScalarIntegerPower.powerProgram,hp,after,relocateInstruction,returned]

theorem returned_halted (s : MachineState) : Halted jitterProgram (returned s) := by
  rfl

theorem parameters_frame (s : MachineState) (i : ℕ)
    (hi : i ∉ [93100,93101,93102,93103,93190,93191,93192]) :
    (run parameters s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [parameters,List.mem_cons,List.not_mem_nil,or_false] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega

end NLARootSeedExactJitter
end
