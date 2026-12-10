module

public import SpectralRegularisation.Implementation.ComplexProductMachineWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.PolynomialProductTreeLeafLoopWork

@[expose] public section

noncomputable section
namespace NLAComplexProductArrayProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAComplexProductMachine

def setupAssignments : List Assignment := [
  .literal 7 0,.literal 42000 0,.add 42001 0 7,.literal 42002 1,.literal 42003 2,
  .add 42004 15 7,.add 42005 16 7,.add 42006 17 7]

def arguments : List Assignment := [
  .literal 7 0,.add 15 42004 7,.add 16 42005 7,.add 17 42006 7]

def beforeArguments : Program := code setupAssignments 0++[.indexBranchLT 42000 42001 9 34]
def beforeProduct : Program := beforeArguments++code arguments 9
def tail : Program := [
  .indexAdd 42004 42004 42003 31,.indexAdd 42005 42005 42003 32,
  .indexAdd 42006 42006 42003 33,.indexAdd 42000 42000 42002 8,.halt]

def arrayProgram : Program := embedProgram beforeProduct productProgram tail (.copy 0 0 30)
def ready (s : MachineState) : MachineState := run setupAssignments s
def argumentState (s : MachineState) : MachineState := run arguments s

def advanced (s : MachineState) : MachineState :=
  {s with
    pc := 33
    indices := Function.update (Function.update (Function.update s.indices
      42004 (s.indices 42004+s.indices 42003)) 42005 (s.indices 42005+s.indices 42003))
      42006 (s.indices 42006+s.indices 42003)}

theorem beforeArguments_length : beforeArguments.length = 9 := by
  simp [beforeArguments,code_length,setupAssignments]
theorem beforeProduct_length : beforeProduct.length = 13 := by
  simp [beforeProduct,beforeArguments_length,code_length,arguments]
theorem arrayProgram_length : arrayProgram.length = 35 := by
  simp [arrayProgram,embedProgram,beforeProduct_length,productProgram_length,tail]

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute arrayProgram 8 s = some (ready s) := by
  have h := code_execute setupAssignments []
    ([.indexBranchLT 42000 42001 9 34]++code arguments 9++
      productProgram.map (relocateInstruction 13 (.copy 0 0 30))++tail) s hpc
  rw [show setupAssignments.length=8 by rfl] at h
  rw [arrayProgram,embedProgram,beforeProduct_length]
  simpa only [beforeProduct,beforeArguments,List.nil_append,List.length_nil,
    List.append_assoc,ready] using h

theorem guard_fetch : arrayProgram[8]? = some (.indexBranchLT 42000 42001 9 34) := by
  have h := instruction_at_prefix (code setupAssignments 0)
    (code arguments 9++productProgram.map (relocateInstruction 13 (.copy 0 0 30))++tail)
    (.indexBranchLT 42000 42001 9 34)
  rw [arrayProgram,embedProgram,beforeProduct_length]
  simpa only [code_length,setupAssignments,List.length_cons,List.length_nil,
    beforeProduct,beforeArguments,List.append_assoc,List.singleton_append,List.cons_append,
    List.nil_append,Nat.reduceAdd] using h

theorem arguments_execute (s : MachineState) (hpc : s.pc = 9) :
    execute arrayProgram 4 s = some (argumentState s) := by
  have h := code_execute arguments beforeArguments
    (productProgram.map (relocateInstruction 13 (.copy 0 0 30))++tail) s
      (by simpa only [beforeArguments_length] using hpc)
  rw [show arguments.length=4 by rfl,beforeArguments_length] at h
  rw [arrayProgram,embedProgram,beforeProduct_length]
  simpa only [beforeProduct,List.append_assoc,argumentState] using h

theorem advance_execute (s : MachineState) (hpc : s.pc = 30) :
    execute arrayProgram 3 s = some (advanced s) := by
  simp [execute,step,arrayProgram,embedProgram,beforeProduct,beforeArguments,code,
    setupAssignments,arguments,productProgram,tail,hpc,advanced]

theorem increment_fetch : arrayProgram[33]? = some (.indexAdd 42000 42000 42002 8) := by
  decide
theorem halt_fetch : arrayProgram[34]? = some .halt := by decide

theorem product_execute (s : MachineState) (hpc : s.pc = 13)  :
    ∃ final, execute arrayProgram 17 s = some final ∧ final.pc = 30 ∧
      NLAPolynomialDegree.readComplex final.memory (s.indices 17) 0 = leftValue s * rightValue s ∧
      (∀ x, x < s.indices 17 ∨ s.indices 17+2 ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 4 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 8 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨result,he,hStop,hPc,hw,hm,hi,hr⟩ := productProgram_in_caller beforeProduct tail
    (.copy 0 0 30) s (by simpa only [beforeProduct_length] using hpc)
  let final : MachineState := {result with pc := 30}
  change arrayProgram[result.pc]? = some (.copy 0 0 30) at hStop
  have hReturn : execute arrayProgram 1 result = some final := by
    simp [execute,step,hStop,final]
  have hTrace : execute arrayProgram (16+1) s = some final := by
    rw [execute_add]
    change Option.bind (execute (embedProgram beforeProduct productProgram tail (.copy 0 0 30)) 16 s) _ = _
    rw [he,Option.bind_some]
    exact hReturn
  exact ⟨final,hTrace,rfl,hw,hm,hi,hr⟩

end NLAComplexProductArrayProgram
