module

public import SpectralRegularisation.Implementation.RootPaperDyadicRadiusStateWork
public import SpectralRegularisation.Implementation.RootPaperDyadicRadiusStepsWork

@[expose] public section

/-! Actual least-count halving execution and raw fixed-program endpoint.
Every runtime state and division guard is constructed from legal inputs.
The count is proof-side termination data, never a machine input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPaperDyadicRadius
open DeterministicSpectralRegularisation

theorem loop_complete (initial : MachineState) (hx : 0 < threshold initial)
    (hu : threshold initial < 1) (remaining : ℕ) :
    ∀ (k : ℕ) (state : MachineState),k+remaining=halvingCount (threshold initial) →
      Ready initial k state →
    ∃ final,execute radiusProgram (4*remaining+2) state=some final ∧
      Halted radiusProgram final ∧ final.pc=18 ∧ Result initial final := by
  induction remaining with
  | zero =>
    intro k state hk h
    have hk' : k=halvingCount (threshold initial) := by omega
    subst k
    exact ⟨stopped state,by simpa using stop_execute h (halvingCount_spec (threshold initial) hx),
      stopped_halted state,rfl,stopped_Result hx hu h⟩
  | succ remaining ih =>
    intro k state hk h
    have hGuard:=halvingCount_min (threshold initial) hx k (by omega)
    have hStep:=loop_execute h hGuard
    obtain ⟨final,he,hh,hpc,hResult⟩:=ih (k+1) (loopNext state) (by omega) h.next
    refine ⟨final,?_,hh,hpc,hResult⟩
    rw [show 4*(remaining+1)+2=4+(4*remaining+2) by omega,execute_add,hStep,Option.bind_some]
    exact he

theorem radiusProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hn : 2 ≤ initial.indices 0) (hL : 1 ≤ initial.indices 91010)
    (hm : 1 ≤ initial.indices 107700) (hmn : initial.indices 107700 ≤ initial.indices 0)
    (hd : 0 < initial.registers 90000) (hu : initial.registers 90000 < 1/2) :
    ∃ final,execute radiusProgram (4*halvingCount (threshold initial)+16) initial=some final ∧
      Halted radiusProgram final ∧ final.pc=18 ∧ Result initial final := by
  have hPrepare:=prepare_execute initial hp (by omega) hL
  have hx:=threshold_positive initial (by omega) hL hm hd
  have hxOne:=threshold_lt_one initial hn hL hm hmn hd hu
  obtain ⟨final,he,hh,hpc,hResult⟩:=loop_complete initial hx hxOne
    (halvingCount (threshold initial)) 0 (prepared initial) (by omega) (prepared_ready initial)
  refine ⟨final,?_,hh,hpc,hResult⟩
  rw [show 4*halvingCount (threshold initial)+16=14+(4*halvingCount (threshold initial)+2) by omega,
    execute_add,hPrepare,Option.bind_some]
  exact he

theorem exists_fixed_paper_radius :
    ∃ p : Program,p.length=19 ∧
      ∀ initial : MachineState,initial.pc=0 → 2 ≤ initial.indices 0 →
        1 ≤ initial.indices 91010 → 1 ≤ initial.indices 107700 →
        initial.indices 107700 ≤ initial.indices 0 → 0 < initial.registers 90000 →
        initial.registers 90000 < 1/2 →
        ∃ final,execute p (4*halvingCount (threshold initial)+16) initial=some final ∧
          Halted p final ∧ final.pc=18 ∧ Result initial final := by
  exact ⟨radiusProgram,program_length,radiusProgram_correct⟩

end NLARootPaperDyadicRadius
end
