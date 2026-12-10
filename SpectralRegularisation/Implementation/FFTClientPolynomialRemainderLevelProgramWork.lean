module

/- Attributed source port of PolynomialRemainderLevelProgramWork; original pinned source SHA256 91b727b3795c6c6aae26022fd64a1daee207247e6b91797baedaf6769330c816. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialRemainderPairTreeWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialRemainderLevelProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 7 0,.literal 2450 0,.add 2451 2480 7,.literal 2452 1,.add 2453 2481 7,
  .add 2454 2482 7,.add 2455 2483 7,.add 2456 2484 7,.add 2457 2485 7,.add 2458 2486 7,
  .literal 2463 2,.mul 2460 2458 2463,.literal 2464 4,.mul 2459 2453 2464]

def arguments : List Assignment := [
  .literal 7 0,.add 2400 2453 7,.add 2401 2454 7,.add 2402 2455 7,
  .add 2403 2456 7,.add 2404 2457 7,.add 2405 2458 7]

def beforeArguments (k : ℕ) : Program := code setupAssignments 0++
  [.indexBranchLT 2450 2451 15 ((NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+26)]
def beforePair (k : ℕ) : Program := beforeArguments k++code arguments 15

def tail (k : ℕ) : Program := [
  .indexAdd 2454 2454 2459 ((NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+23),
  .indexAdd 2455 2455 2460 ((NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+24),
  .indexAdd 2456 2456 2459 ((NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+25),
  .indexAdd 2450 2450 2452 14,.halt]

def levelProgram (k : ℕ) : Program := embedProgram (beforePair k)
  (NLAFFTClientPolynomialRemainderPairProgram.pairProgram k) (tail k)
  (.copy 0 0 ((NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+22))

def ready (s : MachineState) : MachineState := run setupAssignments s
def argumentState (s : MachineState) : MachineState := run arguments s

def advanced (k : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc := (NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+25
    indices := Function.update (Function.update (Function.update s.indices
      2454 (s.indices 2454+s.indices 2459)) 2455 (s.indices 2455+s.indices 2460))
        2456 (s.indices 2456+s.indices 2459)}

theorem beforeArguments_length (k : ℕ) : (beforeArguments k).length = 15 := by
  simp [beforeArguments,code_length,setupAssignments]

theorem beforePair_length (k : ℕ) : (beforePair k).length = 22 := by
  simp [beforePair,beforeArguments_length,code_length,arguments]

theorem levelProgram_length (k : ℕ) :
    (levelProgram k).length = (NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+27 := by
  simp [levelProgram,embedProgram,beforePair_length,tail]
  omega

theorem setup_execute (k : ℕ) (s : MachineState) (hpc : s.pc = 0) :
    execute (levelProgram k) 14 s = some (ready s) := by
  have he := code_execute setupAssignments []
    ([.indexBranchLT 2450 2451 15 ((NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+26)]++code arguments 15++
      (NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).map
        (relocateInstruction 22 (.copy 0 0 ((NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+22)))++tail k) s hpc
  rw [show setupAssignments.length = 14 by rfl] at he
  rw [levelProgram,embedProgram,beforePair_length]
  simpa only [beforePair,beforeArguments,List.nil_append,List.length_nil,List.append_assoc,ready] using he

theorem guard_fetch (k : ℕ) : (levelProgram k)[14]? =
    some (.indexBranchLT 2450 2451 15 ((NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+26)) := by
  have he := instruction_at_prefix (code setupAssignments 0)
    (code arguments 15++(NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).map
      (relocateInstruction 22 (.copy 0 0 ((NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+22)))++tail k)
    (.indexBranchLT 2450 2451 15 ((NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+26))
  rw [levelProgram,embedProgram,beforePair_length]
  simpa only [code_length,setupAssignments,List.length_cons,List.length_nil,beforePair,beforeArguments,
    List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,Nat.reduceAdd] using he

theorem arguments_execute (k : ℕ) (s : MachineState) (hpc : s.pc = 15) :
    execute (levelProgram k) 7 s = some (argumentState s) := by
  have he := code_execute arguments (beforeArguments k)
    ((NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).map
      (relocateInstruction 22 (.copy 0 0 ((NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+22)))++tail k)
    s (hpc.trans (beforeArguments_length k).symm)
  rw [show arguments.length = 7 by rfl,beforeArguments_length] at he
  rw [levelProgram,embedProgram,beforePair_length]
  simpa only [beforePair,List.append_assoc,argumentState] using he

theorem arguments_values (s : MachineState) :
    (argumentState s).indices 2400 = s.indices 2453 ∧
    (argumentState s).indices 2401 = s.indices 2454 ∧
    (argumentState s).indices 2402 = s.indices 2455 ∧
    (argumentState s).indices 2403 = s.indices 2456 ∧
    (argumentState s).indices 2404 = s.indices 2457 ∧
    (argumentState s).indices 2405 = s.indices 2458 := by
  simp [argumentState,run,arguments,applyAssignment,destination,value]

theorem arguments_memory (s : MachineState) : (argumentState s).memory = s.memory := run_memory arguments s
theorem arguments_registers (s : MachineState) : (argumentState s).registers = s.registers := run_reals arguments s

theorem arguments_indices (s : MachineState) (r : ℕ) (hr : 2450 ≤ r) :
    (argumentState s).indices r = s.indices r := by
  apply run_index_outside
  simp [arguments,destination]
  omega

theorem tail_fetch (k i : ℕ) :
    (levelProgram k)[(NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+22+i]? = (tail k)[i]? := by
  let leading := beforePair k++(NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).map
    (relocateInstruction 22 (.copy 0 0 ((NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+22)))
  have hLen : leading.length = (NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+22 := by
    simp [leading,beforePair_length,Nat.add_comm]
  have he : (leading++tail k)[leading.length+i]? = (tail k)[i]? := by
    rw [List.getElem?_append_right (by omega)]
    simp
  simpa only [hLen,leading,levelProgram,embedProgram,beforePair_length,List.append_assoc] using he

theorem increment_fetch (k : ℕ) :
    (levelProgram k)[(NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+25]? = some (.indexAdd 2450 2450 2452 14) := by
  simpa only [tail,List.getElem?_cons_succ,List.getElem?_cons_zero] using tail_fetch k 3

theorem halt_fetch (k : ℕ) :
    (levelProgram k)[(NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+26]? = some .halt := by
  simpa only [tail,List.getElem?_cons_succ,List.getElem?_cons_zero] using tail_fetch k 4

theorem advance_execute (k : ℕ) (s : MachineState)
    (hpc : s.pc = (NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+22) :
    execute (levelProgram k) 3 s = some (advanced k s) := by
  have h0 := tail_fetch k 0
  have h1 := tail_fetch k 1
  have h2 := tail_fetch k 2
  simp only [Nat.add_zero,tail,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1 h2
  simp [execute,step,hpc,h0,h1,h2,advanced]

theorem advanced_indices (k : ℕ) (s : MachineState) (r : ℕ) (hp : r ≠ 2454) (hq : r ≠ 2455) (ho : r ≠ 2456) :
    (advanced k s).indices r = s.indices r := by
  simp [advanced,Function.update_of_ne hp,Function.update_of_ne hq,Function.update_of_ne ho]

end NLAFFTClientPolynomialRemainderLevelProgram
