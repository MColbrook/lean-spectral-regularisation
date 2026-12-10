module

public import SpectralRegularisation.Implementation.ComplexDiskFilterLinkWork

@[expose] public section

/-! Charged source/count normalization after the stable disk filter.
The five actual index instructions copy the returned count to the ordinary
input count and exchange the two bases. No array word or real register moves.
This separate module does not change the frozen filter code or theorem. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexDiskFilterNormalize
open DeterministicSpectralRegularisation

def normalizeProgram : Program := [
  .indexLiteral 2 0 1,.indexAdd 3 15 2 2,.indexAdd 0 1 2 3,
  .indexAdd 15 16 2 4,.indexAdd 16 3 2 5,.halt]

def normalizeState (s : MachineState) : MachineState :=
  let f := Function.update s.indices 2 0
  let f := Function.update f 3 (s.indices 15)
  let f := Function.update f 0 (s.indices 1)
  let f := Function.update f 15 (s.indices 16)
  {s with pc := 5,indices := Function.update f 16 (s.indices 15)}

theorem normalizeProgram_length : normalizeProgram.length = 6 := rfl

theorem normalize_execute (s : MachineState) (hpc : s.pc = 0) :
    execute normalizeProgram 5 s = some (normalizeState s) := by
  simp [execute,step,normalizeProgram,normalizeState,hpc]

theorem normalize_halted (s : MachineState) :
    Halted normalizeProgram (normalizeState s) := by
  simp [Halted,normalizeProgram,normalizeState]

theorem normalize_values (s : MachineState) :
    (normalizeState s).indices 0=s.indices 1 ∧
    (normalizeState s).indices 1=s.indices 1 ∧
    (normalizeState s).indices 15=s.indices 16 ∧
    (normalizeState s).indices 16=s.indices 15 ∧
    (normalizeState s).memory=s.memory ∧ (normalizeState s).registers=s.registers := by
  simp [normalizeState]

theorem normalize_indices (s : MachineState) (r : ℕ)
    (h0 : r≠0) (h2 : r≠2) (h3 : r≠3) (h15 : r≠15) (h16 : r≠16) :
    (normalizeState s).indices r=s.indices r := by
  simp [normalizeState,Function.update_of_ne,h0,h2,h3,h15,h16]

theorem smaller_swapped_separation (B O N K : ℕ) (hK : K≤N)
    (hSep : Disjoint (Set.Ico B (B+2*N)) (Set.Ico O (O+2*N))) :
    Disjoint (Set.Ico O (O+2*K)) (Set.Ico B (B+2*K)) := by
  apply hSep.symm.mono
  · intro a ha
    simp only [Set.mem_Ico] at ha ⊢
    omega
  · intro a ha
    simp only [Set.mem_Ico] at ha ⊢
    omega

theorem normalize_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc=before.length) :
    ∃ u,execute (embedProgram before normalizeProgram after stop) 5 s=some u ∧
      (embedProgram before normalizeProgram after stop)[u.pc]?=some stop ∧
      u.indices 0=s.indices 1 ∧ u.indices 1=s.indices 1 ∧
      u.indices 15=s.indices 16 ∧ u.indices 16=s.indices 15 ∧
      u.memory=s.memory ∧ u.registers=s.registers ∧
      (∀ r,20≤r → u.indices r=s.indices r) := by
  let initial : MachineState := {s with pc:=0}
  have he := normalize_execute initial rfl
  have hh := normalize_halted initial
  have hStart : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have ht := embedProgram_execute before normalizeProgram after stop 5 initial (normalizeState initial) he
  rw [hStart] at ht
  refine ⟨relocateState before.length (normalizeState initial),ht,
    embedProgram_halt_target before normalizeProgram after stop (normalizeState initial) hh,?_,?_,?_,?_,rfl,rfl,?_⟩
  · exact (normalize_values initial).1
  · exact (normalize_values initial).2.1
  · exact (normalize_values initial).2.2.1
  · exact (normalize_values initial).2.2.2.1
  · intro r hr
    exact normalize_indices initial r (by omega) (by omega) (by omega) (by omega) (by omega)

end NLAComplexDiskFilterNormalize
end
