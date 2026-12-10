module

/- Attributed source port of BatchedMonicReciprocalSetupWork; original pinned source SHA256 59af3c955fa674a17812aafded071ad58e2b43fa5d5da6887c4842bccfd272cf. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedMonicReciprocalDataWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedMonicReciprocalSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedMonicReciprocalData

def setupAssignments : List Assignment := [
  .literal 28099 0,.add 28080 0 28099,.add 28081 15 28099,.add 28082 17 28099,
  .literal 28098 1,.add 28083 28080 28098,.sub 28084 28080 28098,.literal 28097 2,
  .mul 28085 28080 28097,.add 28085 28082 28085,
  .mul 28086 28083 28097,.add 28086 28085 28086,
  .add 0 28083 28099,.add 16 28085 28099]

def reciprocalAssignments : List Assignment := [
  .add 1040 28085 28099,.add 1041 28083 28099,
  .add 1042 28084 28099,.add 1026 28086 28099]

def copyAssignments : List Assignment := [
  .add 0 28084 28099,.add 1 28084 28099,
  .mul 27997 1024 28097,.add 16 28086 27997,.add 17 28082 28099]

structure Cached (n source arena : ℕ) (s : MachineState) : Prop where
  order : s.indices 28080=n
  source_eq : s.indices 28081=source
  arena_eq : s.indices 28082=arena
  count : s.indices 28083=n+1
  keep : s.indices 28084=n-1
  reversed : s.indices 28085=reversedBase n arena
  work : s.indices 28086=workBase n arena
  zero : s.indices 28099=0
  two : s.indices 28097=2

theorem setup_length : setupAssignments.length=14 := by decide
theorem reciprocal_length : reciprocalAssignments.length=4 := by decide
theorem copy_length : copyAssignments.length=5 := by decide

theorem cached_transfer (n source arena : ℕ) (s t : MachineState) (h : Cached n source arena s)
    (hi : ∀ i,28080 ≤ i → t.indices i=s.indices i) : Cached n source arena t := by
  constructor
  · exact (hi 28080 (by decide)).trans h.order
  · exact (hi 28081 (by decide)).trans h.source_eq
  · exact (hi 28082 (by decide)).trans h.arena_eq
  · exact (hi 28083 (by decide)).trans h.count
  · exact (hi 28084 (by decide)).trans h.keep
  · exact (hi 28085 (by decide)).trans h.reversed
  · exact (hi 28086 (by decide)).trans h.work
  · exact (hi 28099 (by decide)).trans h.zero
  · exact (hi 28097 (by decide)).trans h.two

theorem setup_values (n source arena : ℕ) (s : MachineState)
    (hn : s.indices 0=n) (hSource : s.indices 15=source) (hArena : s.indices 17=arena) :
    Cached n source arena (run setupAssignments s) ∧
      (run setupAssignments s).indices 0=n+1 ∧
      (run setupAssignments s).indices 15=source ∧
      (run setupAssignments s).indices 16=reversedBase n arena := by
  refine ⟨?_,?_,?_,?_⟩
  · constructor <;> simp [setupAssignments,run,applyAssignment,destination,value,
      hn,hSource,hArena,reversedBase,workBase] <;> omega
  all_goals simp [setupAssignments,run,applyAssignment,destination,value,
    hn,hSource,hArena,reversedBase,workBase] <;> omega


theorem setup_high (s : MachineState) (i : ℕ) (hi : 28100 ≤ i) :
    (run setupAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have h : ∀ a∈setupAssignments,destination a<28100 := by simp [setupAssignments,destination]
  have hd:=h a ha
  omega

theorem reciprocal_values (n source arena : ℕ) (s : MachineState) (h : Cached n source arena s) :
    (run reciprocalAssignments s).indices 1040=reversedBase n arena ∧
      (run reciprocalAssignments s).indices 1041=n+1 ∧
      (run reciprocalAssignments s).indices 1042=n-1 ∧
      (run reciprocalAssignments s).indices 1026=workBase n arena := by
  simp [reciprocalAssignments,run,applyAssignment,destination,value,
    h.reversed,h.count,h.keep,h.work,h.zero]

theorem copy_values (n source arena : ℕ) (s : MachineState) (h : Cached n source arena s)
    (hP : s.indices 1024=precision n) :
    (run copyAssignments s).indices 0=n-1 ∧ (run copyAssignments s).indices 1=n-1 ∧
      (run copyAssignments s).indices 16=temporaryBase n arena ∧
      (run copyAssignments s).indices 17=arena := by
  simp [copyAssignments,run,applyAssignment,destination,value,temporaryBase,
    h.keep,h.work,h.arena_eq,h.zero,h.two,hP] <;> omega

theorem reciprocal_high (s : MachineState) (i : ℕ) (hi : 28080 ≤ i) :
    (run reciprocalAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have h : ∀ a∈reciprocalAssignments,destination a<28080 := by simp [reciprocalAssignments,destination]
  have hd:=h a ha
  omega

theorem copy_high (s : MachineState) (i : ℕ) (hi : 28080 ≤ i) :
    (run copyAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have h : ∀ a∈copyAssignments,destination a<28080 := by simp [copyAssignments,destination]
  have hd:=h a ha
  omega

end NLAFFTClientBatchedMonicReciprocalSetup
