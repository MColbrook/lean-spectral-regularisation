module

/- Attributed source port of PolynomialInterpolationLevelProgramWork; original pinned source SHA256 1d1ca9563dbf4ebe97506557facf9b9387cb6f8d577e8282e28856eb5a208a73. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialInterpolationParentWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTreeLevelLoopWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialInterpolationLevelProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree

def setupAssignments : List Assignment := [
  .literal 7 0,.literal 3008 0,.add 3009 3000 7,.literal 3010 1,.literal 3011 2,
  .add 3012 3002 7,.add 3013 3003 7,.add 3014 3004 7,
  .mul 3015 3005 3011,.mul 3016 3006 3011]

def arguments : List Assignment := [
  .literal 7 0,.add 1100 3001 7,.add 1101 3012 7,.add 1102 3013 7,
  .add 1103 3013 3006,.add 1104 3012 3005,.add 1105 3014 7]

def rowCode (k : ℕ) : Program := NLAFFTClientPolynomialRowMachine.concreteRowProgram k
def rowClock (k P : ℕ) : ℕ := 2*NLAQuotientProductClientBackend.rootClock k P+22*(2*P-1)+34
def rowExtent (k P : ℕ) : ℕ := 2*((4+67*k)*P)

def beforeArguments (k : ℕ) : Program := code setupAssignments 0++
  [.indexBranchLT 3008 3009 11 ((rowCode k).length+22)]
def beforeRow (k : ℕ) : Program := beforeArguments k++code arguments 11
def tail (k : ℕ) : Program := [
  .indexAdd 3012 3012 3015 ((rowCode k).length+19),
  .indexAdd 3013 3013 3016 ((rowCode k).length+20),
  .indexAdd 3014 3014 3007 ((rowCode k).length+21),
  .indexAdd 3008 3008 3010 10,.halt]
def levelProgram (k : ℕ) : Program := embedProgram (beforeRow k) (rowCode k) (tail k)
  (.copy 0 0 ((rowCode k).length+18))

def ready (s : MachineState) : MachineState := run setupAssignments s
def argumentState (s : MachineState) : MachineState := run arguments s
def advanced (k : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc := (rowCode k).length+21
    indices := Function.update (Function.update (Function.update s.indices
      3012 (s.indices 3012+s.indices 3015)) 3013 (s.indices 3013+s.indices 3016))
      3014 (s.indices 3014+s.indices 3007)}

theorem beforeArguments_length (k : ℕ) : (beforeArguments k).length = 11 := by
  simp [beforeArguments,code_length,setupAssignments]
theorem beforeRow_length (k : ℕ) : (beforeRow k).length = 18 := by
  simp [beforeRow,beforeArguments_length,code_length,arguments]
theorem levelProgram_length (k : ℕ) : (levelProgram k).length = (rowCode k).length+23 := by
  simp [levelProgram,embedProgram,beforeRow_length,tail]
  omega

theorem setup_execute (k : ℕ) (s : MachineState) (hpc : s.pc = 0) :
    execute (levelProgram k) 10 s = some (ready s) := by
  have h := code_execute setupAssignments []
    ([.indexBranchLT 3008 3009 11 ((rowCode k).length+22)]++code arguments 11++
      (rowCode k).map (relocateInstruction 18 (.copy 0 0 ((rowCode k).length+18)))++tail k) s hpc
  rw [show setupAssignments.length=10 by rfl] at h
  rw [levelProgram,embedProgram,beforeRow_length]
  simpa only [beforeRow,beforeArguments,List.nil_append,List.length_nil,List.append_assoc,ready] using h

theorem guard_fetch (k : ℕ) : (levelProgram k)[10]? =
    some (.indexBranchLT 3008 3009 11 ((rowCode k).length+22)) := by
  have h := instruction_at_prefix (code setupAssignments 0)
    (code arguments 11++(rowCode k).map (relocateInstruction 18 (.copy 0 0 ((rowCode k).length+18)))++tail k)
    (.indexBranchLT 3008 3009 11 ((rowCode k).length+22))
  rw [levelProgram,embedProgram,beforeRow_length]
  simpa only [code_length,setupAssignments,List.length_cons,List.length_nil,beforeRow,beforeArguments,
    List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,Nat.reduceAdd] using h

theorem arguments_execute (k : ℕ) (s : MachineState) (hpc : s.pc = 11) :
    execute (levelProgram k) 7 s = some (argumentState s) := by
  have h := code_execute arguments (beforeArguments k)
    ((rowCode k).map (relocateInstruction 18 (.copy 0 0 ((rowCode k).length+18)))++tail k)
    s (hpc.trans (beforeArguments_length k).symm)
  rw [show arguments.length=7 by rfl,beforeArguments_length] at h
  rw [levelProgram,embedProgram,beforeRow_length]
  simpa only [beforeRow,List.append_assoc,argumentState] using h

theorem arguments_values (s : MachineState) :
    (argumentState s).indices 1100 = s.indices 3001 ∧
    (argumentState s).indices 1101 = s.indices 3012 ∧
    (argumentState s).indices 1102 = s.indices 3013 ∧
    (argumentState s).indices 1103 = s.indices 3013+s.indices 3006 ∧
    (argumentState s).indices 1104 = s.indices 3012+s.indices 3005 ∧
    (argumentState s).indices 1105 = s.indices 3014 := by
  simp [argumentState,run,arguments,applyAssignment,destination,value]

theorem argumentState_indices (s : MachineState) :
    ∀ r, 3000 ≤ r → (argumentState s).indices r = s.indices r := by
  intro r hr
  apply run_index_outside
  simp [arguments,destination]
  omega

theorem tail_fetch (k : ℕ) (i : Fin 5) :
    (levelProgram k)[18+(rowCode k).length+i.val]? = (tail k)[i.val]? := by
  rw [levelProgram,embedProgram,List.getElem?_append_right]
  · simp [beforeRow_length,List.length_map]
  · simp [beforeRow_length,List.length_map]

theorem increment_fetch (k : ℕ) : (levelProgram k)[(rowCode k).length+21]? =
    some (.indexAdd 3008 3008 3010 10) := by
  have h := tail_fetch k ⟨3,by decide⟩
  simpa [tail,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
theorem halt_fetch (k : ℕ) : (levelProgram k)[(rowCode k).length+22]? = some .halt := by
  have h := tail_fetch k ⟨4,by decide⟩
  simpa [tail,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem advance_execute (k : ℕ) (s : MachineState) (hpc : s.pc = (rowCode k).length+18) :
    execute (levelProgram k) 3 s = some (advanced k s) := by
  have h0 := tail_fetch k ⟨0,by decide⟩
  have h1 := tail_fetch k ⟨1,by decide⟩
  have h2 := tail_fetch k ⟨2,by decide⟩
  simp only [tail,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1 h2
  rw [show 18+(rowCode k).length+0=(rowCode k).length+18 by omega] at h0
  rw [show 18+(rowCode k).length+1=(rowCode k).length+19 by omega] at h1
  rw [show 18+(rowCode k).length+2=(rowCode k).length+20 by omega] at h2
  simp [execute,step,hpc,h0,h1,h2,advanced]

end NLAFFTClientPolynomialInterpolationLevelProgram
