module

public import SpectralRegularisation.Implementation.SourceStructuredGramAlgebraWork
public import SpectralRegularisation.Implementation.StructuredWordPaddingProgramWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceRowStackProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

structure Inputs (rows cols left right output : ℕ) (s : MachineState) : Prop where
  rows_eq : s.indices 7700=rows
  cols_eq : s.indices 7701=cols
  left_eq : s.indices 7702=left
  right_eq : s.indices 7703=right
  output_eq : s.indices 7704=output

def wordCount (rows cols : ℕ) : ℕ := 2*rows*cols

def allocationArguments : List Assignment := [
  .literal 7712 0,.literal 7714 2,.mul 7713 7700 7701,
  .mul 7710 7713 7714,.add 7711 7704 7710]
def firstArguments : List Assignment :=
  [.add 0 7710 7712,.add 15 7702 7712,.add 16 7704 7712]
def lastArguments : List Assignment :=
  [.add 0 7710 7712,.add 15 7703 7712,.add 16 7711 7712]

def sources : List Program := [program allocationArguments,program firstArguments,
  copyWordsProgram,program lastArguments,copyWordsProgram]
def stackProgram : Program := chainCode sources 0 (programSize sources)++[.halt]

structure Caches (rows cols left right output : ℕ) (s : MachineState) : Prop extends Inputs rows cols left right output s where
  count_eq : s.indices 7710=wordCount rows cols
  second_eq : s.indices 7711=output+wordCount rows cols
  zero : s.indices 7712=0

theorem allocation_input_frame (s : MachineState) (i : ℕ) (hLo : 7700 ≤ i) (hHi : i ≤ 7704) :
    (run allocationArguments s).indices i=s.indices i := by
  apply run_index_outside
  simp [allocationArguments,destination]
  omega

theorem allocation_high_frame (s : MachineState) (i : ℕ) (hi : 7720 ≤ i) :
    (run allocationArguments s).indices i=s.indices i := by
  apply run_index_outside
  simp [allocationArguments,destination]
  omega

theorem allocation_values (rows cols left right output : ℕ) (s : MachineState)
    (h : Inputs rows cols left right output s) :
    Caches rows cols left right output (run allocationArguments s) := by
  constructor
  · exact ⟨(allocation_input_frame s 7700 (by decide) (by decide)).trans h.rows_eq,
      (allocation_input_frame s 7701 (by decide) (by decide)).trans h.cols_eq,
      (allocation_input_frame s 7702 (by decide) (by decide)).trans h.left_eq,
      (allocation_input_frame s 7703 (by decide) (by decide)).trans h.right_eq,
      (allocation_input_frame s 7704 (by decide) (by decide)).trans h.output_eq⟩
  all_goals simp [allocationArguments,run,applyAssignment,value,destination,wordCount,
    h.rows_eq,h.cols_eq,h.output_eq,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem arguments_high_frame (code : List Assignment) (hc : code=firstArguments ∨ code=lastArguments)
    (s : MachineState) (i : ℕ) (hi : 18 ≤ i) : (run code s).indices i=s.indices i := by
  apply run_index_outside
  rcases hc with rfl|rfl <;> simp [firstArguments,lastArguments,destination] <;> omega

theorem first_arguments_values (rows cols left right output : ℕ) (s : MachineState)
    (h : Caches rows cols left right output s) :
    (run firstArguments s).indices 0=wordCount rows cols ∧
    (run firstArguments s).indices 15=left ∧ (run firstArguments s).indices 16=output := by
  simp [firstArguments,run,applyAssignment,value,destination,h.count_eq,h.left_eq,h.output_eq,h.zero]

theorem last_arguments_values (rows cols left right output : ℕ) (s : MachineState)
    (h : Caches rows cols left right output s) :
    (run lastArguments s).indices 0=wordCount rows cols ∧
    (run lastArguments s).indices 15=right ∧
    (run lastArguments s).indices 16=output+wordCount rows cols := by
  simp [lastArguments,run,applyAssignment,value,destination,h.count_eq,h.right_eq,h.second_eq,h.zero]

theorem caches_transfer (rows cols left right output : ℕ) {s t : MachineState}
    (h : Caches rows cols left right output s) (hi : ∀ i, 18 ≤ i → t.indices i=s.indices i) :
    Caches rows cols left right output t := by
  exact ⟨⟨(hi 7700 (by decide)).trans h.rows_eq,(hi 7701 (by decide)).trans h.cols_eq,
    (hi 7702 (by decide)).trans h.left_eq,(hi 7703 (by decide)).trans h.right_eq,
    (hi 7704 (by decide)).trans h.output_eq⟩,
    (hi 7710 (by decide)).trans h.count_eq,(hi 7711 (by decide)).trans h.second_eq,
    (hi 7712 (by decide)).trans h.zero⟩

theorem stackProgram_length : stackProgram.length=39 := rfl

end NLASourceRowStackProgram
