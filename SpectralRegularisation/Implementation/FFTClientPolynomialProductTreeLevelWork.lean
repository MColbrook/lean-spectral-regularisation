module

/- Attributed source port of PolynomialProductTreeLevelWork; original pinned source SHA256 40308c2add549bd6e5a5ad7a65f7732af8fe058ce2dad14d847024a61a585b23. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.QuotientProductClientBackendWork
public import SpectralRegularisation.Implementation.PolynomialProductTreeLeafLoopWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTreeLevel
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree

def setupAssignments : List Assignment := [
  .literal 7 0,.literal 2086 0,.add 2087 2080 7,.literal 2088 1,.literal 2089 2,
  .add 2090 2082 7,.add 2091 2083 7,.mul 2092 2084 2089,.literal 2094 4,.mul 2093 2081 2094]

def arguments : List Assignment := [
  .literal 7 0,.add 0 2081 7,.add 1 2081 7,.add 15 2090 7,
  .add 16 2090 2084,.add 17 2091 7,.add 18 2091 2093]

def beforeArguments (k : ℕ) : Program := code setupAssignments 0++
  [.indexBranchLT 2086 2087 11 ((NLAQuotientProductClientBackend.rootProgram k).length+21)]

def beforeProduct (k : ℕ) : Program := beforeArguments k++code arguments 11

def tail (k : ℕ) : Program := [
  .indexAdd 2090 2090 2092 ((NLAQuotientProductClientBackend.rootProgram k).length+19),
  .indexAdd 2091 2091 2085 ((NLAQuotientProductClientBackend.rootProgram k).length+20),
  .indexAdd 2086 2086 2088 10,.halt]

def levelProgram (k : ℕ) : Program := embedProgram (beforeProduct k)
  (NLAQuotientProductClientBackend.rootProgram k) (tail k) (.copy 0 0 ((NLAQuotientProductClientBackend.rootProgram k).length+18))

def ready (s : MachineState) : MachineState := run setupAssignments s

def argumentState (s : MachineState) : MachineState := run arguments s

def advanced (k : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc := (NLAQuotientProductClientBackend.rootProgram k).length+20
    indices := Function.update (Function.update s.indices 2090 (s.indices 2090+s.indices 2092))
      2091 (s.indices 2091+s.indices 2085)}

theorem beforeArguments_length (k : ℕ) : (beforeArguments k).length = 11 := by
  simp [beforeArguments,code_length,setupAssignments]

theorem beforeProduct_length (k : ℕ) : (beforeProduct k).length = 18 := by
  simp [beforeProduct,beforeArguments_length,code_length,arguments]

theorem levelProgram_length (k : ℕ) :
    (levelProgram k).length = (NLAQuotientProductClientBackend.rootProgram k).length+22 := by
  simp [levelProgram,embedProgram,beforeProduct_length,tail]
  omega

theorem setup_execute (k : ℕ) (s : MachineState) (hpc : s.pc = 0) :
    execute (levelProgram k) 10 s = some (ready s) := by
  have h := code_execute setupAssignments []
    ([.indexBranchLT 2086 2087 11 ((NLAQuotientProductClientBackend.rootProgram k).length+21)]++
      code arguments 11++(NLAQuotientProductClientBackend.rootProgram k).map
        (relocateInstruction 18 (.copy 0 0 ((NLAQuotientProductClientBackend.rootProgram k).length+18)))++tail k) s hpc
  rw [show setupAssignments.length = 10 by rfl] at h
  rw [levelProgram,embedProgram,beforeProduct_length]
  simpa only [beforeProduct,beforeArguments,List.nil_append,List.length_nil,
    List.append_assoc,ready] using h

theorem guard_fetch (k : ℕ) :
    (levelProgram k)[10]? = some (.indexBranchLT 2086 2087 11 ((NLAQuotientProductClientBackend.rootProgram k).length+21)) := by
  have h := instruction_at_prefix (code setupAssignments 0)
    (code arguments 11++(NLAQuotientProductClientBackend.rootProgram k).map
      (relocateInstruction 18 (.copy 0 0 ((NLAQuotientProductClientBackend.rootProgram k).length+18)))++tail k)
    (.indexBranchLT 2086 2087 11 ((NLAQuotientProductClientBackend.rootProgram k).length+21))
  rw [levelProgram,embedProgram,beforeProduct_length]
  simpa only [code_length,setupAssignments,List.length_cons,List.length_nil,
    beforeProduct,beforeArguments,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,
    Nat.reduceAdd] using h

theorem arguments_execute (k : ℕ) (s : MachineState) (hpc : s.pc = 11) :
    execute (levelProgram k) 7 s = some (argumentState s) := by
  have h := code_execute arguments (beforeArguments k)
    ((NLAQuotientProductClientBackend.rootProgram k).map
      (relocateInstruction 18 (.copy 0 0 ((NLAQuotientProductClientBackend.rootProgram k).length+18)))++tail k)
    s (hpc.trans (beforeArguments_length k).symm)
  rw [show arguments.length = 7 by rfl] at h
  rw [levelProgram,embedProgram,beforeProduct_length]
  rw [beforeArguments_length] at h
  simpa only [beforeProduct,List.append_assoc,argumentState] using h

theorem arguments_values (s : MachineState) :
    (argumentState s).indices 0 = s.indices 2081 ∧
    (argumentState s).indices 1 = s.indices 2081 ∧
    (argumentState s).indices 15 = s.indices 2090 ∧
    (argumentState s).indices 16 = s.indices 2090+s.indices 2084 ∧
    (argumentState s).indices 17 = s.indices 2091 ∧
    (argumentState s).indices 18 = s.indices 2091+s.indices 2093 := by
  simp [argumentState,run,arguments,applyAssignment,destination,value]

theorem argumentState_indices (s : MachineState) :
    ∀ r, 2080 ≤ r → (argumentState s).indices r = s.indices r := by
  intro r hr
  apply run_index_outside
  simp [arguments,destination]
  omega

theorem argumentState_memory (s : MachineState) : (argumentState s).memory = s.memory :=
  run_memory arguments s

theorem argumentState_registers (s : MachineState) : (argumentState s).registers = s.registers :=
  run_reals arguments s

theorem tail_fetch (k i : ℕ) :
    (levelProgram k)[(NLAQuotientProductClientBackend.rootProgram k).length+18+i]? = (tail k)[i]? := by
  let leading := beforeProduct k++(NLAQuotientProductClientBackend.rootProgram k).map
    (relocateInstruction 18 (.copy 0 0 ((NLAQuotientProductClientBackend.rootProgram k).length+18)))
  have hLen : leading.length = (NLAQuotientProductClientBackend.rootProgram k).length+18 := by
    simp [leading,beforeProduct_length,Nat.add_comm]
  have h : (leading++tail k)[leading.length+i]? = (tail k)[i]? := by
    rw [List.getElem?_append_right (by omega)]
    simp
  simpa only [hLen,leading,levelProgram,embedProgram,beforeProduct_length,List.append_assoc] using h

theorem increment_fetch (k : ℕ) :
    (levelProgram k)[(NLAQuotientProductClientBackend.rootProgram k).length+20]? = some (.indexAdd 2086 2086 2088 10) := by
  simpa only [tail,List.getElem?_cons_succ,List.getElem?_cons_zero] using tail_fetch k 2

theorem halt_fetch (k : ℕ) :
    (levelProgram k)[(NLAQuotientProductClientBackend.rootProgram k).length+21]? = some .halt := by
  simpa only [tail,List.getElem?_cons_succ,List.getElem?_cons_zero] using tail_fetch k 3

theorem advance_execute (k : ℕ) (s : MachineState)
    (hpc : s.pc = (NLAQuotientProductClientBackend.rootProgram k).length+18) :
    execute (levelProgram k) 2 s = some (advanced k s) := by
  have h0 := tail_fetch k 0
  have h1 := tail_fetch k 1
  simp only [Nat.add_zero,tail,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1
  simp [execute,step,hpc,h0,h1,advanced]

theorem advanced_indices (k : ℕ) (s : MachineState) (r : ℕ) (hp : r ≠ 2090) (ho : r ≠ 2091) :
    (advanced k s).indices r = s.indices r := by
  simp [advanced,Function.update_of_ne hp,Function.update_of_ne ho]

end NLAFFTClientPolynomialProductTreeLevel
