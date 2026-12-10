module

public import SpectralRegularisation.Implementation.ComplexUnitLastRowCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAComplexUnitLastRowData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAComplexUnitLastRowProgram NLAComplexUnitLastRowCalls

structure Cached (k output : ℕ) (s : MachineState) : Prop where
 k_eq : s.indices 49540=k
 output_eq : s.indices 49541=output
 capacity : s.indices 49542=k+1
 words : s.indices 49543=2*(k+1)
 oneAt : s.indices 49544=output+2*k
 end_eq : s.indices 49545=output+2*(k+1)
 zero_eq : s.indices 49590=0
 one_eq : s.indices 49591=1
 two_eq : s.indices 49592=2

theorem setup_cached (radix k output : ℕ) (s : MachineState)
    (hk : s.indices 49400=k) (ho : s.indices 49401=output) :
    Cached k output (prepared radix 0 1 setupAssignments s) := by
  constructor <;>
    simp [prepared_index,setupAssignments,run,applyAssignment,value,destination,
      hk,ho,Nat.mul_comm]

theorem setup_arguments (radix k output : ℕ) (s : MachineState)
    (hk : s.indices 49400=k) (ho : s.indices 49401=output) :
    let t:=prepared radix 0 1 setupAssignments s
    t.indices 0=2*(k+1) ∧ t.indices 16=output := by
  dsimp only
  simp [prepared_index,setupAssignments,run,applyAssignment,value,destination,
    hk,ho,Nat.mul_comm]

theorem cached_high_transfer (k output threshold : ℕ) (s t : MachineState)
    (h : Cached k output s) (hb : threshold≤49540)
    (hi : ∀i,threshold≤ i → t.indices i=s.indices i) : Cached k output t := by
  exact ⟨(hi _ (by omega)).trans h.k_eq,
    (hi _ (by omega)).trans h.output_eq,
    (hi _ (by omega)).trans h.capacity,
    (hi _ (by omega)).trans h.words,
    (hi _ (by omega)).trans h.oneAt,
    (hi _ (by omega)).trans h.end_eq,
    (hi _ (by omega)).trans h.zero_eq,
    (hi _ (by omega)).trans h.one_eq,
    (hi _ (by omega)).trans h.two_eq⟩

theorem cached_prepared (radix b next k output : ℕ) (s : MachineState)
    (h : Cached k output s) (xs : List Assignment)
    (hx : xs=copyAssignments ∨ xs=returnAssignments) :
    Cached k output (prepared radix b next xs s) := by
  apply cached_high_transfer k output 49540 s _ h (by decide)
  intro i hi
  apply prepared_high
  intro a ha
  have hd : ∀a∈xs,destination a<49540 := by
    rcases hx with rfl|rfl <;> simp [copyAssignments,returnAssignments,destination]
  have hda:=hd a ha
  omega

theorem callResult_memory (radix b next : ℕ) (s : MachineState) :
    (callResult radix b next s).memory=s.memory := rfl
theorem callResult_indices (radix b next : ℕ) (s : MachineState) :
    (callResult radix b next s).indices=s.indices := rfl
theorem callResult_reals (radix b next : ℕ) (s : MachineState) :
    (callResult radix b next s).registers=s.registers := rfl
theorem callResult_pc (radix b next : ℕ) (s : MachineState) :
    (callResult radix b next s).pc=address radix next := rfl
theorem prepared_pc (radix b next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared radix b next xs s).pc=address radix next := rfl

theorem cached_callResult (radix b next k output : ℕ) (s : MachineState)
    (h : Cached k output s) : Cached k output (callResult radix b next s) := by
  apply cached_high_transfer k output 49540 s _ h (by decide)
  intro i hi
  rfl

theorem copy_arguments (radix k output : ℕ) (s : MachineState) (h : Cached k output s) :
    (prepared radix 2 3 copyAssignments s).indices 16=output+2*k := by
  simp [prepared_index,copyAssignments,run,applyAssignment,value,destination,
    h.zero_eq,h.oneAt]

theorem return_arguments (radix k output : ℕ) (s : MachineState) (h : Cached k output s) :
    let t:=prepared radix 4 5 returnAssignments s
    t.indices 0=k+1 ∧ t.indices 15=output ∧
      t.indices 16=output+2*(k+1) ∧ t.indices 17=output+2*(k+1) := by
  dsimp only
  simp [prepared_index,returnAssignments,run,applyAssignment,value,destination,
    h.zero_eq,h.capacity,h.output_eq,h.end_eq]

theorem setting_high (radix b next : ℕ) (xs : List Assignment) (s : MachineState)
    (hx : xs=setupAssignments ∨ xs=copyAssignments ∨ xs=returnAssignments)
    (i : ℕ) (hi : 49600≤ i) :
    (prepared radix b next xs s).indices i=s.indices i := by
  apply prepared_high
  intro a ha
  have hd : ∀a∈xs,destination a<49600 := by
    rcases hx with rfl|rfl|rfl <;>
      simp [setupAssignments,copyAssignments,returnAssignments,destination]
  have hda:=hd a ha
  omega

theorem returned_halted (radix : ℕ) (s : MachineState) :
    Halted (unitRowProgram radix) (prepared radix 4 5 returnAssignments s) :=
  program_halted radix _ (prepared_pc radix 4 5 returnAssignments s)

end NLAComplexUnitLastRowData
