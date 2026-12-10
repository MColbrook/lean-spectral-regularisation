module

public import SpectralRegularisation.Implementation.RootIndividualRootLayoutWork
public import SpectralRegularisation.Implementation.RootIndividualAllocatedCoordinatesWork

@[expose] public section

/-! Join the complex scalar writer and the ordinary root-argument setter.
The packed snapshot preserves the already stored bases, proxy, normalized
columns and their denominators. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualCoordinateCall
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence
  NLANaturalIndexCode

def packCode:=sequenceProgram coreCode (program rootSet)
def packed (f : MachineState) : MachineState :=
  relocateState coreCode.length (rootReady {(scalarWritten {f with pc:=0}) with pc:=0})

theorem pack_exec (f : MachineState) :
    execute packCode 23 {f with pc:=0}=some (packed f) ∧ Halted packCode (packed f) := by
  obtain ⟨ex,h⟩:=core_exec {f with pc:=0} rfl
  have n:=program_correct rootSet {(scalarWritten {f with pc:=0}) with pc:=0} rfl
  exact ⟨execute_sequence _ _ _ _ _ _ _ ex h n.1,halted_sequence _ _ _ n.2.1⟩

theorem packed_words (f : MachineState) :
    let g:=packed f
    g.indices 0=f.indices 128310 ∧ g.indices 1=1 ∧ g.indices 2=1 ∧
      g.indices 15=f.indices 120004 ∧ g.indices 16=f.indices 128313 ∧
      g.indices 17=f.indices 110013 ∧ g.indices 18=f.indices 110012 ∧
      g.indices 19=f.indices 120002 ∧ g.indices 20=f.indices 120003 ∧ g.indices 21=f.indices 127205 ∧
      g.indices 31=f.indices 128315 ∧ g.indices 91010=f.indices 91010 := by
  have h:=root_words {(scalarWritten {f with pc:=0}) with pc:=0}
  simpa [packed,relocateState,scalarWritten,Function.update] using h

theorem packed_high (f : MachineState) (i : ℕ) (hi : 90000 ≤ i) (lo : i < 128330) :
    (packed f).indices i=f.indices i := by
  exact (root_high _ i hi (by omega)).trans (core_indices _ i (Or.inl lo))

theorem packed_mem (f : MachineState) :
    (packed f).memory=(scalarWritten {f with pc:=0}).memory :=run_memory _ _

theorem preserved (f : MachineState) (n : ℕ) (b : MachineState) (cl : Columns n b f) :
    (∀ i,i < b.indices 31+2*n+2*n → (packed f).memory i=f.memory i) ∧
      NLAPolynomialDegree.readComplex (packed f).memory (f.indices 128313) 0=rawScalar f ∧
      NLAPolynomialDegree.readComplex (packed f).memory (f.indices 128314) 0=
        rawScalar f*(f.registers 128320:ℂ)*(f.registers 128321:ℂ) := by
  have e : f.indices 128313+2 ≤ f.indices 128314:=by rw [cl.raw,cl.scaled]
  rw [packed_mem]
  refine ⟨?_,core_words {f with pc:=0} e⟩
  intro i hi
  exact core_memory {f with pc:=0} i (Or.inl (by change i<f.indices 128313;rwa [cl.raw])) e

end NLARootIndividualCoordinateCall
end
