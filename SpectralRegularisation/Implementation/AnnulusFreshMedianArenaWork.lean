module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! A fixed five-step arena preparation. It reserves exactly four words per
current complex candidate and does not clear or charge an unused address gap.
The count/source-swap corollary consumes the established normalized-filter
postconditions; it supplies no future execution or clock witness. -/
noncomputable section
set_option autoImplicit false
namespace NLAAnnulusFreshMedianArena
open DeterministicSpectralRegularisation NLANaturalIndexCode

def arenaAssignments : List Assignment := [
  .add 30021 0 0,.add 30021 30021 30021,.literal 30022 0,
  .add 16 30012 30022,.add 30012 30012 30021]

def arenaProgram : Program := program arenaAssignments

theorem arenaProgram_length : arenaProgram.length=6 := by
  simp [arenaProgram,program_length,arenaAssignments]

theorem arena_index_frame (s : MachineState) (i : ℕ)
    (h16 : i≠16) (hF : i≠30012) (hS1 : i≠30021) (hS2 : i≠30022) :
    (run arenaAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp [arenaAssignments] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> simp_all [destination]

theorem arenaProgram_correct (K F : ℕ) (s : MachineState) (hpc : s.pc=0)
    (hK : s.indices 0=K) (hF : s.indices 30012=F) :
    ∃ final,execute arenaProgram 5 s=some final ∧ Halted arenaProgram final ∧
      final.pc=5 ∧ final.indices 0=K ∧ final.indices 15=s.indices 15 ∧
      final.indices 16=F ∧ final.indices 30012=F+4*K ∧
      final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ i,i≠16 → i≠30012 → i≠30021 → i≠30022 → final.indices i=s.indices i) ∧
      (s.indices 15+2*K≤F → final.indices 15+2*final.indices 0≤final.indices 16) := by
  obtain ⟨he,hh,hp⟩:=program_correct arenaAssignments s hpc
  have h0 : (run arenaAssignments s).indices 0=K :=
    (arena_index_frame s 0 (by decide) (by decide) (by decide) (by decide)).trans hK
  have h15 : (run arenaAssignments s).indices 15=s.indices 15 :=
    arena_index_frame s 15 (by decide) (by decide) (by decide) (by decide)
  have h16 : (run arenaAssignments s).indices 16=F := by
    simp [arenaAssignments,run,applyAssignment,destination,value,hF]
  have hFront : (run arenaAssignments s).indices 30012=F+4*K := by
    simp [arenaAssignments,run,applyAssignment,destination,value,hF,hK]
    omega
  refine ⟨run arenaAssignments s,he,hh,hp,h0,h15,h16,hFront,
    run_memory _ _,run_reals _ _,arena_index_frame s,?_⟩
  intro hReady
  simpa only [h0,h15,h16] using hReady

theorem arenaProgram_in_caller (before after : Program) (stop : Instruction)
    (K F : ℕ) (s : MachineState) (hpc : s.pc=before.length)
    (hK : s.indices 0=K) (hF : s.indices 30012=F) :
    ∃ final,execute (embedProgram before arenaProgram after stop) 5 s=some final ∧
      (embedProgram before arenaProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+5 ∧ final.indices 0=K ∧ final.indices 15=s.indices 15 ∧
      final.indices 16=F ∧ final.indices 30012=F+4*K ∧
      final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ i,i≠16 → i≠30012 → i≠30021 → i≠30022 → final.indices i=s.indices i) ∧
      (s.indices 15+2*K≤F → final.indices 15+2*final.indices 0≤final.indices 16) := by
  obtain ⟨t,he,hh,hp,hRest⟩:=arenaProgram_correct K F {s with pc:=0} rfl hK hF
  have hs : relocateState before.length {s with pc:=0}=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have h:=embedProgram_execute before arenaProgram after stop 5 {s with pc:=0} t he
  rw [hs] at h
  exact ⟨relocateState before.length t,h,embedProgram_halt_target before _ after stop t hh,
    congrArg (before.length+·) hp,hRest⟩

theorem filtered_source_fits_new_frontier (prepared filtered : MachineState)
    (hPrepared : prepared.indices 30012=prepared.indices 16+4*prepared.indices 0)
    (hHalf : filtered.indices 0≤prepared.indices 0/2)
    (hSwap : filtered.indices 15=prepared.indices 16)
    (hProtected : filtered.indices 30012=prepared.indices 30012) :
    filtered.indices 15+2*filtered.indices 0≤filtered.indices 30012 := by
  rw [hProtected,hPrepared,hSwap]
  omega

end NLAAnnulusFreshMedianArena
end
