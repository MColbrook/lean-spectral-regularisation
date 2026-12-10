module

public import SpectralRegularisation.Implementation.StructuredInverseDFSClockExecutionWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSRootProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseDFSHalf NLAStructuredInverseDFSProgram

/-- Runtime ordinary Nat metadata; the recursion level is not a machine input. -/
structure Inputs (N w base cursor : ℕ) (s : MachineState) : Prop where
  dimension : s.indices 6100=N
  width : s.indices 6101=w
  base_eq : s.indices 6102=base
  cursor_eq : s.indices 6103=cursor

def setupArguments : List Assignment :=
  [.literal 6010 0,.literal 6011 1,.literal 6012 2,
    .add 6000 6100 6010,.add 6004 6101 6010,.add 6003 6102 6010,
    .add 6005 6103 6010,.add 6006 6010 6010,.add 6001 6010 6010]

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [program setupArguments,controller scheme]

def rootProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (programSize (sources scheme))++[.halt]

def rootClock (q R level w : ℕ) : ℕ := NLAStructuredInverseDFSClock.treeClock q R level w+12

theorem setup_entry (N w base cursor : ℕ) (s : MachineState) (h : Inputs N w base cursor s) :
    EntryInputs N w base cursor 0 (run setupArguments {s with pc:=0}) := by
  constructor
  all_goals simp [setupArguments,run,applyAssignment,value,destination,h.dimension,h.width,h.base_eq,h.cursor_eq]

theorem setup_index_frame (s : MachineState) (i : ℕ) (hi : 6100 ≤ i) :
    (run setupArguments {s with pc:=0}).indices i=s.indices i := by
  apply run_index_outside
  simp [setupArguments,destination]
  omega

end NLAStructuredInverseDFSRootProgram

