module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantInvariantDraftWork
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

/-! Actual diagonal load, norm, accumulator multiplication and lower-row initialization. All
matrix words are read from memory. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation NLAPolynomialDegree

def diagonalEntryAddress (s : MachineState) : ℕ :=
  (s.indices 42620*s.indices 42603+s.indices 42620)*s.indices 42602+s.indices 42605

def pivotLoaded (s : MachineState) : MachineState :=
  { s with
    pc:=69
    indices:=Function.update (Function.update s.indices 42630 (diagonalEntryAddress s))
      42631 (diagonalEntryAddress s+s.indices 42601)
    registers:=Function.update (Function.update s.registers 4 (s.memory (diagonalEntryAddress s)))
      5 (s.memory (diagonalEntryAddress s+s.indices 42601))}

def pivotNormed (s : MachineState) : MachineState :=
  { s with
    pc:=72
    registers:=Function.update (Function.update (Function.update s.registers
      10 (s.registers 4*s.registers 4)) 11 (s.registers 5*s.registers 5))
      10 (s.registers 4*s.registers 4+s.registers 5*s.registers 5)}

def pivotMultiplied (s : MachineState) : MachineState :=
  { s with
    pc:=80
    registers:=Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update s.registers
      6 (s.registers 2*s.registers 4)) 7 (s.registers 3*s.registers 5))
      6 (s.registers 2*s.registers 4-s.registers 3*s.registers 5))
      7 (s.registers 2*s.registers 5))
      11 (s.registers 3*s.registers 4))
      7 (s.registers 2*s.registers 5+s.registers 3*s.registers 4))
      2 (s.registers 2*s.registers 4-s.registers 3*s.registers 5))
      3 (s.registers 2*s.registers 5+s.registers 3*s.registers 4)}

def pivotReady (s : MachineState) : MachineState :=
  { pivotMultiplied (pivotNormed (pivotLoaded s)) with
    pc:=81
    indices:=Function.update (pivotLoaded s).indices 42622 (s.indices 42620+s.indices 42601)}

theorem pivotLoaded_execute (s : MachineState) (hp : s.pc=62) :
    execute determinantProgram 7 s=some (pivotLoaded s) := by
  simp [execute,step,determinantProgram,hp,pivotLoaded,diagonalEntryAddress]

theorem pivotNormed_execute (s : MachineState) (hp : s.pc=69) :
    execute determinantProgram 3 s=some (pivotNormed s) := by
  simp [execute,step,determinantProgram,hp,pivotNormed]

theorem pivotMultiplied_execute (s : MachineState) (hp : s.pc=72) :
    execute determinantProgram 8 s=some (pivotMultiplied s) := by
  simp [execute,step,determinantProgram,hp,pivotMultiplied]

theorem pivotReady_execute (s : MachineState) (hp : s.pc=62) :
    execute determinantProgram 19 s=some (pivotReady s) := by
  have last : execute determinantProgram 1 (pivotMultiplied (pivotNormed (pivotLoaded s)))=
      some (pivotReady s) := by
    simp [execute,step,determinantProgram,pivotReady,pivotMultiplied,pivotNormed,pivotLoaded]
  rw [show 19=7+(3+(8+1)) from rfl,execute_add,pivotLoaded_execute s hp,Option.bind_some,
    execute_add,pivotNormed_execute _ rfl,Option.bind_some,
    execute_add,pivotMultiplied_execute _ rfl,Option.bind_some]
  exact last

theorem pivotReady_words (s : MachineState) (hOne : s.indices 42601=1) (hTwo : s.indices 42602=2) :
    (⟨(pivotReady s).registers 4,(pivotReady s).registers 5⟩:ℂ)=
      readComplex s.memory (s.indices 42605) (s.indices 42620*s.indices 42603+s.indices 42620) := by
  have ha : diagonalEntryAddress s=s.indices 42605+2*(s.indices 42620*s.indices 42603+s.indices 42620) := by
    simp only [diagonalEntryAddress,hTwo];ring
  apply Complex.ext <;> simp [pivotReady,pivotMultiplied,pivotNormed,pivotLoaded,readComplex,ha,hOne]

theorem pivotReady_norm (s : MachineState) :
    (pivotReady s).registers 10=
      (pivotReady s).registers 4*(pivotReady s).registers 4+
        (pivotReady s).registers 5*(pivotReady s).registers 5 := by
  simp [pivotReady,pivotMultiplied,pivotNormed,pivotLoaded]

theorem pivotReady_accumulator (s : MachineState) :
    (⟨(pivotReady s).registers 2,(pivotReady s).registers 3⟩:ℂ)=
      (⟨s.registers 2,s.registers 3⟩:ℂ)*
        (⟨(pivotReady s).registers 4,(pivotReady s).registers 5⟩:ℂ) := by
  apply Complex.ext <;> simp [pivotReady,pivotMultiplied,pivotNormed,pivotLoaded]

theorem pivotReady_keeps_indices (s : MachineState) (r : ℕ) (hr : r < 42622) :
    (pivotReady s).indices r=s.indices r := by
  simp [pivotReady,pivotLoaded,pivotNormed,pivotMultiplied,show r≠42622 by omega,
    show r≠42630 by omega,show r≠42631 by omega]

theorem pivotReady_row (s : MachineState) :
    (pivotReady s).indices 42622=s.indices 42620+s.indices 42601 := by simp [pivotReady]

theorem pivotReady_memory (s : MachineState) : (pivotReady s).memory=s.memory := rfl

theorem cached_pivotReady (k source arena : ℕ) (s : MachineState) (h : Cached k source arena s) :
    Cached k source arena (pivotReady s) := by
  constructor
  · exact (pivotReady_keeps_indices s 42600 (by omega)).trans h.zero
  · exact (pivotReady_keeps_indices s 42601 (by omega)).trans h.one
  · exact (pivotReady_keeps_indices s 42602 (by omega)).trans h.two
  · exact (pivotReady_keeps_indices s 42603 (by omega)).trans h.order
  · exact (pivotReady_keeps_indices s 42604 (by omega)).trans h.source
  · exact (pivotReady_keeps_indices s 42605 (by omega)).trans h.arena
  · exact (pivotReady_keeps_indices s 42606 (by omega)).trans h.entries
  · exact (pivotReady_keeps_indices s 42607 (by omega)).trans h.words
  · simpa [pivotReady,pivotMultiplied,pivotNormed,pivotLoaded] using h.realZero

end NLAExactPivotDeterminantDraft
