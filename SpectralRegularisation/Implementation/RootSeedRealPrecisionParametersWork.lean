module

public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Actual natural-register setup for the root precision.
Inputs are cached n at91000, the computed L at91010 and zero at91090.
Nine existing natural instructions compute(256*n*(L+1))^8 at4500
and restore n at0. No exponentiation opcode or supplied final bits. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedRealPrecisionParameters
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA

def precisionAssignments : List Assignment := [
  .literal 91091 256,.literal 91092 1,
  .add 91013 91010 91092,.mul 91014 91000 91013,
  .mul 91015 91091 91014,.mul 91016 91015 91015,
  .mul 91017 91016 91016,.mul 4500 91017 91017,.add 0 91000 91090]

def parameterProgram : Program := program precisionAssignments

theorem assignments_safe : Safe precisionAssignments := by decide

theorem parameter_execution (s : MachineState) (hp : s.pc=0) :
    execute parameterProgram 9 s=some (run precisionAssignments s) ∧
      Halted parameterProgram (run precisionAssignments s) ∧
      (run precisionAssignments s).pc=9 := by
  simpa [parameterProgram,precisionAssignments] using program_correct precisionAssignments s hp

theorem parameter_words (n L : ℕ) (s : MachineState)
    (hn : s.indices 91000=n) (hL : s.indices 91010=L) (hz : s.indices 91090=0) :
    (run precisionAssignments s).indices 0=n ∧
      (run precisionAssignments s).indices 4500=(256*n*(L+1))^8 ∧
      (run precisionAssignments s).indices 91010=L := by
  simp [precisionAssignments,run,applyAssignment,value,destination,Function.update_apply,hn,hL,hz]
  ring

theorem parameter_frames (s : MachineState) :
    (run precisionAssignments s).memory=s.memory ∧
      (run precisionAssignments s).registers=s.registers ∧
      (∀i,91093 ≤ i → (run precisionAssignments s).indices i=s.indices i) := by
  refine ⟨run_memory _ _,run_reals _ _,?_⟩
  intro i hi
  apply run_index_outside
  intro a ha
  have hc : precisionAssignments.all (fun b => decide (destination b < 91093))=true := by decide
  have hd : destination a < 91093 := of_decide_eq_true (List.all_eq_true.mp hc a ha)
  omega

end NLARootSeedRealPrecisionParameters
end
