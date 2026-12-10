module

public import SpectralRegularisation.Implementation.RootDirectPenaltyCoefficientOuterLoopWork

@[expose] public section

/-! Literal approved raw endpoint. The only runtime arithmetic guard is
the positive saved delta. Source spans and all aliases are retained.
This quadratic direct routine is not the batch fast penalty query. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDirectPenaltyCoefficient
open DeterministicSpectralRegularisation

theorem program_correct (initial : MachineState) (hp : initial.pc=0)
    (hd : 0 < initial.registers 90000)
    (hE : initial.indices 118000+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hu : initial.indices 118001+2*initial.indices 0 ≤ initial.indices 31)
    (hv : initial.indices 118002+2*initial.indices 0 ≤ initial.indices 31) :
    ∃ final : MachineState,
      execute coefficientProgram (ticks (initial.indices 0)) initial=some final ∧
      Halted coefficientProgram final ∧ final.pc=57 ∧ Result initial final := by
  have hStart:=preparation_execution initial hp hd
  obtain ⟨final,he,hh,hpc,hResult⟩:=outer_remaining initial (order initial) 0 (prepared initial)
    (by omega) rfl (prepared_outer initial)
  refine ⟨final,?_,hh,hpc,hResult⟩
  rw [show ticks (initial.indices 0)=19+((18*order initial+19)*order initial+3) by
    dsimp only [ticks,order];ring,execute_add,hStart,Option.bind_some]
  exact he

theorem exists_fixed_direct_penalty_coefficient :
    ∃ (program : Program) (C : ℕ),program=coefficientProgram ∧ C=64 ∧ 0<C ∧
      ∀ initial : MachineState,initial.pc=0 → 0 < initial.registers 90000 →
        initial.indices 118000+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31 →
        initial.indices 118001+2*initial.indices 0 ≤ initial.indices 31 →
        initial.indices 118002+2*initial.indices 0 ≤ initial.indices 31 →
        ∃ ticks final,execute program ticks initial=some final ∧ Halted program final ∧
          ticks ≤ C*(initial.indices 0+1)^2 ∧ Result initial final := by
  refine ⟨coefficientProgram,64,rfl,rfl,by decide,?_⟩
  intro initial hp hd hE hu hv
  obtain ⟨final,he,hh,hpc,hResult⟩:=program_correct initial hp hd hE hu hv
  exact ⟨ticks (initial.indices 0),final,he,hh,raw_clock_bound _,hResult⟩

end NLARootDirectPenaltyCoefficient
end
