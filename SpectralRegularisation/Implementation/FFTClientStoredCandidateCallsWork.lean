module

/- Attributed actual stored-vector consumer port of StoredCandidateCallsWork; original
strict source SHA256 941ae3eb6ae86c4ca9893778ad053cfb51661819c62bb8f69debab1750f5fc90.
Actual Cauchy calls use the proved fixed32-capable quotient-FFT backend; internal K is
explicit>=32. All runtime n/r/s, source spans, node injectivities/Away, physical values and
original prefix-only memory/REAL41/Nat58500 frames are retained. Returned scratchStart is
not an above-scratch end bound. -/
public import SpectralRegularisation.Implementation.GeneralRectangularProductCallsWork
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidateCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientStoredCandidateProgram

variable {q R : ℕ}

theorem program_at_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (kernel : Program) (hb : b<14)
    (hBlock : block K scheme b=call K scheme b next kernel) :
    candidateProgram K scheme=embedProgram (beforeBlocks K scheme b) kernel (afterBlocks K scheme b)
      (.copy 0 0 (address K scheme next)) := by
  rw [program_split K scheme b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length K scheme b hb]

def callResult (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address K scheme b) s) (address K scheme next)

theorem execute_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (kernel : Program) (hb : b<14)
    (hBlock : block K scheme b=call K scheme b next kernel) (initial result : MachineState)
    (hp : initial.pc=address K scheme b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute (candidateProgram K scheme) (ticks+1) initial=some (callResult K scheme b next result) := by
  let start : MachineState:={initial with pc:=0}
  have hStart : relocateState (beforeBlocks K scheme b).length start=initial := by
    rw [beforeBlocks_length K scheme b hb]
    change {initial with pc:=address K scheme b+0}=initial
    rw [Nat.add_zero,←hp]
  have hRun:=embedProgram_execute (beforeBlocks K scheme b) kernel (afterBlocks K scheme b)
    (.copy 0 0 (address K scheme next)) ticks start result he
  rw [←program_at_call K scheme b next kernel hb hBlock,hStart] at hRun
  have hFetch:=embedProgram_halt_target (beforeBlocks K scheme b) kernel (afterBlocks K scheme b)
    (.copy 0 0 (address K scheme next)) result hh
  rw [←program_at_call K scheme b next kernel hb hBlock] at hFetch
  rw [execute_add,hRun,Option.bind_some]
  simpa only [callResult,beforeBlocks_length K scheme b hb] using
    NLAToomDFSController.copy_self_execute (candidateProgram K scheme)
      (relocateState (beforeBlocks K scheme b).length result) (address K scheme next) hFetch

def prepared (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (assignments : List Assignment) (s : MachineState) : MachineState :=
  callResult K scheme b next (run assignments {s with pc:=0})

theorem setup_execution (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (assignments : List Assignment) (hb : b<14)
    (hBlock : block K scheme b=call K scheme b next (program assignments)) (s : MachineState)
    (hp : s.pc=address K scheme b) :
    execute (candidateProgram K scheme) (assignments.length+1) s=some (prepared K scheme b next assignments s) := by
  have h:=program_correct assignments {s with pc:=0} rfl
  exact execute_call K scheme b next (program assignments) hb hBlock s _ hp assignments.length h.1 h.2.1

theorem prepared_memory (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared K scheme b next assignments s).memory=s.memory := run_memory assignments {s with pc:=0}

theorem prepared_reals (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared K scheme b next assignments s).registers=s.registers := run_reals assignments {s with pc:=0}

theorem prepared_index (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (assignments : List Assignment) (s : MachineState) (i : ℕ) :
    (prepared K scheme b next assignments s).indices i=(run assignments {s with pc:=0}).indices i := by
  dsimp only [prepared,callResult,relocateState,NLAToomDFSController.jumpState]

theorem prepared_high (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (assignments : List Assignment) (s : MachineState)
    (i : ℕ) (hOutside : ∀ a∈assignments,i≠destination a) :
    (prepared K scheme b next assignments s).indices i=s.indices i := by
  rw [prepared_index]
  exact run_index_outside assignments {s with pc:=0} i hOutside

theorem program_halted (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState) (hp : s.pc=address K scheme 13) :
    Halted (candidateProgram K scheme) s := by
  change (candidateProgram K scheme)[s.pc]?=some .halt
  rw [hp,program_split K scheme 13 (by decide),←beforeBlocks_length K scheme 13 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks K scheme 13) (afterBlocks K scheme 13) .halt

end NLAFFTClientStoredCandidateCalls
