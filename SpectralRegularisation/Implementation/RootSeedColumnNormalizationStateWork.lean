module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationProgramWork

@[expose] public section

/-! Exact ordinary setter, guarded scalar and memory-store states. The
returned normalization product is used without any additional approximation. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationState
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootSeedColumnNormalizationProgram

def rowState (s : MachineState) : MachineState :=
  {s with
    pc:=9
    indices:=Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices
        103004 (s.indices 103003*s.indices 103007))
        59001 (s.indices 103021+s.indices 103003*s.indices 103007))
        59600 (s.indices 103022+s.indices 103003*s.indices 103007))
        103008 (s.indices 103023+s.indices 103003*s.indices 103007))
        103009 (s.indices 103003*s.indices 103092))
        103010 (s.indices 103024+s.indices 103003*s.indices 103092))
        103011 (s.indices 103024+s.indices 103003*s.indices 103092+s.indices 103091))
        59000 (s.indices 103020+s.indices 103090)) 59002 1}

def scaleScalar (s : MachineState) : ℝ := s.registers 70*s.registers 78

def scaleState (s : MachineState) : MachineState :=
  {s with
    pc:=6
    indices:=Function.update (Function.update s.indices
      15 (s.indices 103008+s.indices 103090))
      16 (s.indices 103020+s.indices 103090)
    registers:=Function.update (Function.update (Function.update
      (Function.update s.registers 77 (scaleScalar s)) 76 1) 8 (1/scaleScalar s)) 9 0}

def factorState (s : MachineState) : MachineState :=
  {s with
    pc:=3
    registers:=Function.update s.registers 76 0
    memory:=Function.update (Function.update s.memory
      (s.indices 103010) (s.registers 77)) (s.indices 103011) 0}

def advanceState (s : MachineState) : MachineState :=
  {s with
    pc:=1
    indices:=Function.update s.indices 103003 (s.indices 103003+s.indices 103091)}

theorem rowSetup_execution (s : MachineState) (hp : s.pc=0) :
    execute rowSetup 9 s=some (rowState s) ∧ Halted rowSetup (rowState s) := by
  simp [execute,step,rowSetup,rowState,hp,Halted]

theorem scaleSetup_execution (s : MachineState) (hp : s.pc=0)
    (hNonzero : scaleScalar s  ≠  0) :
    execute scaleSetup 6 s=some (scaleState s) ∧ Halted scaleSetup (scaleState s) := by
  have hn : s.registers 70*s.registers 78  ≠  0 := hNonzero
  simp [execute,step,scaleSetup,scaleState,scaleScalar,hp,Halted,hn]

theorem factorStore_execution (s : MachineState) (hp : s.pc=0) :
    execute factorStore 3 s=some (factorState s) ∧ Halted factorStore (factorState s) := by
  simp [execute,step,factorStore,factorState,hp,Halted]

theorem rowAdvance_execution (s : MachineState) (hp : s.pc=0) :
    execute rowAdvance 1 s=some (advanceState s) ∧ Halted rowAdvance (advanceState s) := by
  simp [execute,step,rowAdvance,advanceState,hp,Halted]

theorem scale_scalar (s : MachineState) :
    NLAPolynomialDegree.leadingValue (scaleState s)=(((scaleScalar s)⁻¹:ℝ):ℂ) := by
  apply Complex.ext <;> simp [scaleState,NLAPolynomialDegree.leadingValue,one_div]

theorem initial_values (s : MachineState) :
    (run initialAssignments s).indices 103090=0 ∧
    (run initialAssignments s).indices 103091=1 ∧
    (run initialAssignments s).indices 103092=2 ∧
    (run initialAssignments s).indices 103003=0 ∧
    (run initialAssignments s).indices 103007=2*s.indices 103020 ∧
    (run initialAssignments s).indices 103020=s.indices 103020 ∧
    (run initialAssignments s).indices 103021=s.indices 103021 ∧
    (run initialAssignments s).indices 103022=s.indices 103022 ∧
    (run initialAssignments s).indices 103023=s.indices 103023 ∧
    (run initialAssignments s).indices 103024=s.indices 103024 := by
  simp [initialAssignments,run,applyAssignment,destination,value,Nat.mul_comm]

theorem initial_frame (s : MachineState) (i : ℕ) (hi : 90000  ≤  i)
    (hout : i < 103000 ∨ 104000  ≤  i) :
    (run initialAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp [initialAssignments] at ha
  rcases ha with ha|ha|ha|ha|ha <;> subst a <;> simp only [destination] <;> omega

end NLARootSeedColumnNormalizationState
end
