module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantFactorDraftWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantInvariantDraftWork

@[expose] public section

/-! Complete sixteen-step row setup. It reads the actual current entry, performs the two
guarded real divisions and starts at column j. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation NLAPolynomialDegree

def rowFactorAddress (s : MachineState) : ℕ :=
  (s.indices 42622*s.indices 42603+s.indices 42620)*s.indices 42602+s.indices 42605

def rowFactorLoaded (s : MachineState) : MachineState :=
  { s with
    pc := 89
    indices := Function.update (Function.update s.indices 42630 (rowFactorAddress s))
      42631 (rowFactorAddress s+s.indices 42601)
    registers := Function.update (Function.update s.registers 6 (s.memory (rowFactorAddress s)))
      7 (s.memory (rowFactorAddress s+s.indices 42601)) }

def rowFactorReady (s : MachineState) : MachineState :=
  { factorState (rowFactorLoaded s) with
    pc := 98
    indices := Function.update (factorState (rowFactorLoaded s)).indices 42623
      (s.indices 42620+s.indices 42600) }

theorem rowFactorLoaded_execute (s : MachineState) (hp : s.pc=82) :
    execute determinantProgram 7 s=some (rowFactorLoaded s) := by
  simp [execute,step,determinantProgram,hp,rowFactorLoaded,rowFactorAddress]

theorem rowFactorReady_execute (s : MachineState) (hp : s.pc=82) (hDen : s.registers 10 ≠ 0) :
    execute determinantProgram 16 s=some (rowFactorReady s) := by
  have hf:=factor_execute (rowFactorLoaded s) rfl (by simpa [rowFactorLoaded] using hDen)
  have hb : execute determinantProgram 1 (factorState (rowFactorLoaded s))=some (rowFactorReady s) := by
    simp [execute,step,determinantProgram,rowFactorReady,factorState,rowFactorLoaded]
  rw [show 16=7+(8+1) from rfl,execute_add,rowFactorLoaded_execute s hp,Option.bind_some,
    execute_add,hf,Option.bind_some]
  exact hb

theorem rowFactorLoaded_value (s : MachineState) (hOne : s.indices 42601=1) (hTwo : s.indices 42602=2) :
    (⟨(rowFactorLoaded s).registers 6,(rowFactorLoaded s).registers 7⟩:ℂ)=
      readComplex s.memory (s.indices 42605) (s.indices 42622*s.indices 42603+s.indices 42620) := by
  have ha : rowFactorAddress s=s.indices 42605+2*(s.indices 42622*s.indices 42603+s.indices 42620) := by
    simp only [rowFactorAddress,hTwo];ring
  apply Complex.ext <;> simp [rowFactorLoaded,readComplex,ha,hOne]

theorem rowFactorReady_value (s : MachineState) (hOne : s.indices 42601=1) (hTwo : s.indices 42602=2)
    (hNorm : s.registers 10=s.registers 4*s.registers 4+s.registers 5*s.registers 5) :
    (⟨(rowFactorReady s).registers 12,(rowFactorReady s).registers 13⟩:ℂ)=
      readComplex s.memory (s.indices 42605) (s.indices 42622*s.indices 42603+s.indices 42620)/
        (⟨s.registers 4,s.registers 5⟩:ℂ) := by
  have he:=factor_value (rowFactorLoaded s) (by simpa [rowFactorLoaded] using hNorm)
  rw [rowFactorLoaded_value s hOne hTwo] at he
  simpa [rowFactorReady,rowFactorLoaded] using he

theorem rowFactorReady_keeps_indices (s : MachineState) (r : ℕ) (hr : r < 42623) :
    (rowFactorReady s).indices r=s.indices r := by
  simp [rowFactorReady,factorState,rowFactorLoaded,show r ≠ 42623 by omega,
    show r ≠ 42630 by omega,show r ≠ 42631 by omega]

theorem rowFactorReady_keeps_reals (s : MachineState) (r : ℕ) (hr : r < 6) :
    (rowFactorReady s).registers r=s.registers r := by
  simp [rowFactorReady,factorState,factorNumerators,rowFactorLoaded,
    show r ≠ 6 by omega,show r ≠ 7 by omega,show r ≠ 11 by omega,
    show r ≠ 12 by omega,show r ≠ 13 by omega]

theorem rowFactorReady_norm (s : MachineState) : (rowFactorReady s).registers 10=s.registers 10 := by
  simp [rowFactorReady,factorState,factorNumerators,rowFactorLoaded]

theorem rowFactorReady_column (s : MachineState) :
    (rowFactorReady s).indices 42623=s.indices 42620+s.indices 42600 := by simp [rowFactorReady]

theorem rowFactorReady_memory (s : MachineState) : (rowFactorReady s).memory=s.memory := rfl

theorem cached_rowFactorReady (k source arena : ℕ) (s : MachineState) (h : Cached k source arena s) :
    Cached k source arena (rowFactorReady s) := by
  constructor
  · exact (rowFactorReady_keeps_indices s 42600 (by omega)).trans h.zero
  · exact (rowFactorReady_keeps_indices s 42601 (by omega)).trans h.one
  · exact (rowFactorReady_keeps_indices s 42602 (by omega)).trans h.two
  · exact (rowFactorReady_keeps_indices s 42603 (by omega)).trans h.order
  · exact (rowFactorReady_keeps_indices s 42604 (by omega)).trans h.source
  · exact (rowFactorReady_keeps_indices s 42605 (by omega)).trans h.arena
  · exact (rowFactorReady_keeps_indices s 42606 (by omega)).trans h.entries
  · exact (rowFactorReady_keeps_indices s 42607 (by omega)).trans h.words
  · exact (rowFactorReady_keeps_reals s 0 (by omega)).trans h.realZero

end NLAExactPivotDeterminantDraft
