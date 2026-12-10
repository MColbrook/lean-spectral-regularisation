module

/- One fixed ordinary-array quotient scan with a single scalar callsite.
   Count, addresses, loop branches and return jump are all real instructions. -/
public import SpectralRegularisation.Implementation.ComplexQuotientMachineWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.PolynomialProductTreeLeafLoopWork

@[expose] public section

noncomputable section
namespace NLAComplexQuotientArrayProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAComplexQuotientMachine

def setupAssignments : List Assignment := [
  .literal 7 0,.literal 2740 0,.add 2741 0 7,.literal 2742 1,.literal 2743 2,
  .add 2744 15 7,.add 2745 16 7,.add 2746 17 7]

def arguments : List Assignment := [
  .literal 7 0,.add 15 2744 7,.add 16 2745 7,.add 17 2746 7]

def beforeArguments : Program := code setupAssignments 0++[.indexBranchLT 2740 2741 9 39]
def beforeQuotient : Program := beforeArguments++code arguments 9
def tail : Program := [
  .indexAdd 2744 2744 2743 36,.indexAdd 2745 2745 2743 37,
  .indexAdd 2746 2746 2743 38,.indexAdd 2740 2740 2742 8,.halt]

def arrayProgram : Program := embedProgram beforeQuotient quotientProgram tail (.copy 0 0 35)
def ready (s : MachineState) : MachineState := run setupAssignments s
def argumentState (s : MachineState) : MachineState := run arguments s

def advanced (s : MachineState) : MachineState :=
  {s with
    pc := 38
    indices := Function.update (Function.update (Function.update s.indices
      2744 (s.indices 2744+s.indices 2743)) 2745 (s.indices 2745+s.indices 2743))
      2746 (s.indices 2746+s.indices 2743)}

theorem beforeArguments_length : beforeArguments.length = 9 := by
  simp [beforeArguments,code_length,setupAssignments]
theorem beforeQuotient_length : beforeQuotient.length = 13 := by
  simp [beforeQuotient,beforeArguments_length,code_length,arguments]
theorem arrayProgram_length : arrayProgram.length = 40 := by
  simp [arrayProgram,embedProgram,beforeQuotient_length,quotientProgram_length,tail]

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute arrayProgram 8 s = some (ready s) := by
  have h := code_execute setupAssignments []
    ([.indexBranchLT 2740 2741 9 39]++code arguments 9++
      quotientProgram.map (relocateInstruction 13 (.copy 0 0 35))++tail) s hpc
  rw [show setupAssignments.length=8 by rfl] at h
  rw [arrayProgram,embedProgram,beforeQuotient_length]
  simpa only [beforeQuotient,beforeArguments,List.nil_append,List.length_nil,
    List.append_assoc,ready] using h

theorem guard_fetch : arrayProgram[8]? = some (.indexBranchLT 2740 2741 9 39) := by
  have h := instruction_at_prefix (code setupAssignments 0)
    (code arguments 9++quotientProgram.map (relocateInstruction 13 (.copy 0 0 35))++tail)
    (.indexBranchLT 2740 2741 9 39)
  rw [arrayProgram,embedProgram,beforeQuotient_length]
  simpa only [code_length,setupAssignments,List.length_cons,List.length_nil,
    beforeQuotient,beforeArguments,List.append_assoc,List.singleton_append,List.cons_append,
    List.nil_append,Nat.reduceAdd] using h

theorem arguments_execute (s : MachineState) (hpc : s.pc = 9) :
    execute arrayProgram 4 s = some (argumentState s) := by
  have h := code_execute arguments beforeArguments
    (quotientProgram.map (relocateInstruction 13 (.copy 0 0 35))++tail) s
      (by simpa only [beforeArguments_length] using hpc)
  rw [show arguments.length=4 by rfl,beforeArguments_length] at h
  rw [arrayProgram,embedProgram,beforeQuotient_length]
  simpa only [beforeQuotient,List.append_assoc,argumentState] using h

theorem advance_execute (s : MachineState) (hpc : s.pc = 35) :
    execute arrayProgram 3 s = some (advanced s) := by
  simp [execute,step,arrayProgram,embedProgram,beforeQuotient,beforeArguments,code,
    setupAssignments,arguments,quotientProgram,tail,hpc,advanced]

theorem increment_fetch : arrayProgram[38]? = some (.indexAdd 2740 2740 2742 8) := by
  decide
theorem halt_fetch : arrayProgram[39]? = some .halt := by decide

theorem quotient_execute (s : MachineState) (hpc : s.pc = 13) (hDen : denominator s ≠ 0) :
    ∃ final, execute arrayProgram 22 s = some final ∧ final.pc = 35 ∧
      NLAPolynomialDegree.readComplex final.memory (s.indices 17) 0 = numerator s / denominator s ∧
      (∀ x, x < s.indices 17 ∨ s.indices 17+2 ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 4 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 8 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨result,he,hStop,hPc,hw,hm,hi,hr⟩ := quotientProgram_in_caller beforeQuotient tail
    (.copy 0 0 35) s (by simpa only [beforeQuotient_length] using hpc) hDen
  let final : MachineState := {result with pc := 35}
  change arrayProgram[result.pc]? = some (.copy 0 0 35) at hStop
  have hReturn : execute arrayProgram 1 result = some final := by
    simp [execute,step,hStop,final]
  have hTrace : execute arrayProgram (21+1) s = some final := by
    rw [execute_add]
    change Option.bind (execute (embedProgram beforeQuotient quotientProgram tail (.copy 0 0 35)) 21 s) _ = _
    rw [he,Option.bind_some]
    exact hReturn
  exact ⟨final,hTrace,rfl,hw,hm,hi,hr⟩

end NLAComplexQuotientArrayProgram
