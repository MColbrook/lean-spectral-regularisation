module

/- Fixed counted leaf-array control. The eventual loop theorem must derive
   every body execution; this constructor alone is not a tree trace. -/
public import SpectralRegularisation.Implementation.PolynomialInterpolationLeafWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

noncomputable section
namespace NLAPolynomialInterpolationLeafArray
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialInterpolationLeaf

def setupCode : Program := [
  .indexLiteral 7 0 1,.indexLiteral 2052 0 2,.indexAdd 2053 2049 7 3,
  .indexLiteral 2054 1 4,.indexLiteral 2058 2 5,.indexAdd 2056 2050 7 6,
  .indexAdd 2057 2051 7 7]

def arguments : List Assignment := [
  .literal 7 0,.add 0 2052 7,.add 1 2048 7,.add 15 2056 7,.add 16 2057 7]

def beforeArguments : Program := setupCode++[.indexBranchLT 2052 2053 8 41]

def beforeLeaf : Program := beforeArguments++
  (program arguments).map (relocateInstruction 8 (.copy 0 0 14))

def tail : Program := [
  .indexAdd 2056 2056 2058 39,.indexAdd 2057 2057 2055 40,
  .indexAdd 2052 2052 2054 7,.halt]

def leafArrayProgram : Program := embedProgram beforeLeaf leafProgram tail (.copy 0 0 38)

def ready (s : MachineState) : MachineState :=
  {s with
    pc := 7
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update s.indices 7 0) 2052 0)
      2053 (s.indices 2049)) 2054 1) 2058 2) 2056 (s.indices 2050)) 2057 (s.indices 2051)}

def nextState (offset target : ℕ) (s : MachineState) : MachineState :=
  {relocateState offset s with pc := target}

theorem beforeArguments_length : beforeArguments.length = 8 := rfl
theorem beforeLeaf_length : beforeLeaf.length = 14 := rfl
theorem leafArrayProgram_length : leafArrayProgram.length = 42 := rfl

theorem at_arguments : leafArrayProgram =
    embedProgram beforeArguments (program arguments)
      (leafProgram.map (relocateInstruction 14 (.copy 0 0 38))++tail) (.copy 0 0 14) := by
  simp only [leafArrayProgram,embedProgram,beforeLeaf,List.append_assoc]
  rfl

theorem guard_fetch : leafArrayProgram[7]? = some (.indexBranchLT 2052 2053 8 41) := rfl
theorem increment_fetch : leafArrayProgram[40]? = some (.indexAdd 2052 2052 2054 7) := rfl
theorem halt_fetch : leafArrayProgram[41]? = some .halt := rfl

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute leafArrayProgram 7 s = some (ready s) := by
  simp [execute,step,leafArrayProgram,embedProgram,beforeLeaf,beforeArguments,setupCode,ready,hpc]

theorem embedded_continue (before kernel after : Program) (target : ℕ) (s result : MachineState)
    (hpc : s.pc = before.length) (steps : ℕ)
    (he : execute kernel steps {s with pc := 0} = some result) (hh : Halted kernel result) :
    execute (embedProgram before kernel after (.copy 0 0 target)) (steps+1) s =
      some (nextState before.length target result) := by
  let source : MachineState := {s with pc := 0}
  have hStart : relocateState before.length source = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before kernel after (.copy 0 0 target) steps source result he
  rw [hStart] at hTrace
  have hFetch := embedProgram_halt_target before kernel after (.copy 0 0 target) result hh
  rw [execute_add,hTrace,Option.bind_some]
  simp [execute,step,hFetch,nextState]

def argumentState (s : MachineState) : MachineState :=
  nextState 8 14 (run arguments {s with pc := 0})

theorem arguments_execute (s : MachineState) (hpc : s.pc = 8) :
    execute leafArrayProgram 6 s = some (argumentState s) := by
  obtain ⟨he,hh,hp⟩ := program_correct arguments {s with pc := 0} rfl
  rw [at_arguments]
  exact embedded_continue beforeArguments (program arguments) _ 14 s _ hpc 5 he hh

theorem arguments_values (s : MachineState) :
    (argumentState s).indices 0 = s.indices 2052 ∧
    (argumentState s).indices 1 = s.indices 2048 ∧
    (argumentState s).indices 15 = s.indices 2056 ∧
    (argumentState s).indices 16 = s.indices 2057 := by
  simp [argumentState,nextState,relocateState,
    run,arguments,applyAssignment,destination,value]

theorem leaf_execute (s : MachineState) (hpc : s.pc = 14) :
    ∃ steps final, execute leafArrayProgram steps s = some final ∧ final.pc = 38 ∧
      steps ≤ 17 ∧
      (∀ i < 2, NLAPolynomialDegree.readComplex final.memory (s.indices 16) i =
        (leafPolynomial (decide (s.indices 0 < s.indices 1)) (inputWord s)).coeff i) ∧
      (∀ a, a < s.indices 16 ∨ s.indices 16+4 ≤ a → final.memory a = s.memory a) ∧
      (∀ i, i ≠ 2 → i ≠ 3 → final.indices i = s.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t,result,he,hh,hp,ht,hw,hm,hi,hr⟩ := leafProgram_correct {s with pc := 0} rfl
  refine ⟨t+1,nextState 14 38 result,?_,rfl,by omega,hw,hm,hi,hr⟩
  exact embedded_continue beforeLeaf leafProgram tail 38 s result hpc t he hh

def advanced (s : MachineState) : MachineState :=
  {s with
    pc := 40
    indices := Function.update (Function.update s.indices 2056 (s.indices 2056+s.indices 2058))
      2057 (s.indices 2057+s.indices 2055)}

theorem advance_execute (s : MachineState) (hpc : s.pc = 38) :
    execute leafArrayProgram 2 s = some (advanced s) := by
  simp [execute,step,leafArrayProgram,embedProgram,beforeLeaf,beforeArguments,setupCode,
    arguments,program,code,leafProgram,tail,advanced,hpc]

end NLAPolynomialInterpolationLeafArray
