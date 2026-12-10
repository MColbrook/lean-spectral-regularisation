module

public import SpectralRegularisation.Implementation.LocalIterationImplicitRootGeometryWork

@[expose] public section

/-! One actual ordinary Nat addition doubles the already computed root
precision. It changes only Nat4500 and the program counter. This is a
fixed preparation for the implicit root consumer, with no accuracy input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootAdoptionPrecisionProgram
open DeterministicSpectralRegularisation NLALocalIterationImplicitReference

def doubleProgram : Program := [.indexAdd 4500 4500 4500 1,.halt]

def doubleState (s : MachineState) : MachineState :=
  {s with pc:=1,indices:=Function.update s.indices 4500 (2*s.indices 4500)}

def prepared (s : MachineState) : MachineState :=
  {doubleState (NLALocalIterationImplicitReference.prepared s) with pc:=0}

theorem double_correct (s : MachineState) (hp : s.pc=0) :
    execute doubleProgram 1 s=some (doubleState s) ∧ Halted doubleProgram (doubleState s) ∧
      (doubleState s).indices 4500=2*s.indices 4500 ∧
      (doubleState s).memory=s.memory ∧ (doubleState s).registers=s.registers := by
  simp [execute,step,doubleProgram,doubleState,hp,Halted,Nat.two_mul]

theorem double_index_frame (s : MachineState) (i : ℕ) (hi : i ≠ 4500) :
    (doubleState s).indices i=s.indices i := by
  simp only [doubleState,Function.update_of_ne hi]

theorem prepared_order (s : MachineState) : order (prepared s)=order s := rfl

theorem prepared_memory (s : MachineState) : (prepared s).memory=s.memory :=
  NLANaturalIndexCode.run_memory NLALocalIterationRootPrecisionProgram.assignments {s with pc:=0}

theorem prepared_currentMatrix (s : MachineState) : currentMatrix (prepared s)=currentMatrix s := rfl

theorem prepared_bits (s : MachineState) :
    bits (prepared s)=2*NLALocalIterationRootPrecisionProgram.requestedBits
      (order s) (s.indices 91010) := by
  change 2*(NLANaturalIndexCode.run NLALocalIterationRootPrecisionProgram.assignments
    {s with pc:=0}).indices 4500=_
  rw [(NLALocalIterationRootPrecisionProgram.values {s with pc:=0}).2]
  rfl

theorem prepared_stored (s : MachineState) (h : Geometry s) : StoredReference (prepared s) := by
  have old:=NLALocalIterationImplicitReference.prepared_stored s h
  apply NLALocalIterationImplicitReference.Geometry.to_stored old.toGeometry
  · exact double_index_frame _ 0 (by decide)
  · exact double_index_frame _ 1 (by decide)
  · intro i hi hj
    exact double_index_frame _ i (by omega)
  · rfl
  · rw [prepared_order,prepared_bits]
    have hb:=NLALocalIterationRootPrecisionProgram.precision_floor (order s) (s.indices 91010)
      (by have:=h.dimension;omega)
    omega

end NLARootAdoptionPrecisionProgram
end
