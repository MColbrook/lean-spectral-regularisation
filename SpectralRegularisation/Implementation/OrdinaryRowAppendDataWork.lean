module

public import SpectralRegularisation.Implementation.OrdinaryRowAppendCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAOrdinaryRowAppendData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAOrdinaryRowAppendProgram NLAOrdinaryRowAppendCalls

structure Cached (count source tail output : ℕ) (s : MachineState) : Prop where
 count_eq : s.indices 49520=count
 source_eq : s.indices 49521=source
 tail_eq : s.indices 49522=tail
 output_eq : s.indices 49523=output
 capacity_eq : s.indices 49524=count+1
 tailAt_eq : s.indices 49526=output+2*count
 end_eq : s.indices 49528=output+2*(count+1)
 zero_eq : s.indices 49590=0
 one_eq : s.indices 49591=1
 two_eq : s.indices 49592=2

theorem setup_cached (radix count source tail output : ℕ) (s : MachineState)
    (hc : s.indices 49500=count) (hs : s.indices 49501=source)
    (ht : s.indices 49502=tail) (ho : s.indices 49503=output) :
    Cached count source tail output (prepared radix 0 1 setupAssignments s) := by
  constructor <;>
    simp [prepared_index,setupAssignments,run,applyAssignment,value,destination,
      hc,hs,ht,ho,Nat.mul_comm]

theorem setup_arguments (radix count source tail output : ℕ) (s : MachineState)
    (hc : s.indices 49500=count) (hs : s.indices 49501=source)
    (ht : s.indices 49502=tail) (ho : s.indices 49503=output) :
    let t:=prepared radix 0 1 setupAssignments s
    t.indices 0=count+1 ∧ t.indices 1=count ∧
      t.indices 16=source ∧ t.indices 17=output := by
  dsimp only
  simp [prepared_index,setupAssignments,run,applyAssignment,value,destination,
    hc,hs,ht,ho,Nat.mul_comm]

theorem cached_high_transfer (radix count source tail output threshold : ℕ)
    (s t : MachineState) (h : Cached count source tail output s) (hb : threshold≤49520)
    (hi : ∀i,threshold≤ i → t.indices i=s.indices i) :
    Cached count source tail output t := by
  exact ⟨(hi _ (by omega)).trans h.count_eq,
    (hi _ (by omega)).trans h.source_eq,(hi _ (by omega)).trans h.tail_eq,
    (hi _ (by omega)).trans h.output_eq,(hi _ (by omega)).trans h.capacity_eq,
    (hi _ (by omega)).trans h.tailAt_eq,(hi _ (by omega)).trans h.end_eq,
    (hi _ (by omega)).trans h.zero_eq,(hi _ (by omega)).trans h.one_eq,
    (hi _ (by omega)).trans h.two_eq⟩

theorem cached_prepared (radix b next count source tail output : ℕ) (s : MachineState)
    (h : Cached count source tail output s) (xs : List Assignment)
    (hx : xs=copyAssignments ∨ xs=returnAssignments) :
    Cached count source tail output (prepared radix b next xs s) := by
  apply cached_high_transfer radix count source tail output 49520 s _ h (by decide)
  intro i hi
  apply prepared_high
  intro a ha
  have hd : ∀a∈xs,destination a<49520 := by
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

theorem cached_callResult (radix b next count source tail output : ℕ)
    (s : MachineState) (h : Cached count source tail output s) :
    Cached count source tail output (callResult radix b next s) := by
  apply cached_high_transfer radix count source tail output 49520 s _ h (by decide)
  intro i hi
  rfl

theorem copy_arguments (radix count source tail output : ℕ) (s : MachineState)
    (h : Cached count source tail output s) :
    let t:=prepared radix 2 3 copyAssignments s
    t.indices 0=2 ∧ t.indices 15=tail ∧ t.indices 16=output+2*count := by
  dsimp only
  simp [prepared_index,copyAssignments,run,applyAssignment,value,destination,
    h.zero_eq,h.two_eq,h.tail_eq,h.tailAt_eq]

theorem return_arguments (radix count source tail output : ℕ) (s : MachineState)
    (h : Cached count source tail output s) :
    let t:=prepared radix 4 5 returnAssignments s
    t.indices 0=count+1 ∧ t.indices 1=count ∧ t.indices 15=output ∧
      t.indices 16=output+2*(count+1) ∧ t.indices 17=output+2*(count+1) := by
  dsimp only
  simp [prepared_index,returnAssignments,run,applyAssignment,value,destination,
    h.zero_eq,h.capacity_eq,h.count_eq,h.output_eq,h.end_eq]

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
    Halted (appendProgram radix) (prepared radix 4 5 returnAssignments s) :=
  program_halted radix _ (prepared_pc radix 4 5 returnAssignments s)

theorem copy_real_frame (ticks : ℕ) (s final : MachineState)
    (he : execute copyWordsProgram ticks s=some final) :
    ∀i,32≤ i → final.registers i=s.registers i :=
  NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 32 ticks s final
    (by simp [NLARealRegisterFrames.programRealWritesBelow,
      NLARealRegisterFrames.registerDestination,copyWordsProgram]) he

end NLAOrdinaryRowAppendData
