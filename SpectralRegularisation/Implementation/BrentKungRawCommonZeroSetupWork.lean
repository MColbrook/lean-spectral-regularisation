module

public import SpectralRegularisation.Implementation.BrentKungRawCommonZeroProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawCommonZeroSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABrentKungRawCommonZeroProgram

structure Inputs (NW NV NF wbase vbase fbase B : ℕ) (s : MachineState) : Prop where
  modulus_count : s.indices 29000=NW
  denominator_count : s.indices 29001=NV
  numerator_count : s.indices 29002=NF
  modulus : s.indices 29003=wbase
  denominator : s.indices 29004=vbase
  numerator : s.indices 29005=fbase
  arena : s.indices 29006=B

theorem setup_execution (power stage next : ℕ) (args : List Assignment)
    (hb : stage < 6) (hBlock : block power stage=call power stage next (program args))
    (s : MachineState) (hpc : s.pc=address power stage) :
    execute (rawCommonZeroProgram power) (args.length+1) s=some (prepared power stage next args s) := by
  obtain ⟨he,hh,hp⟩:=program_correct args {s with pc:=0} rfl
  exact execute_call power stage next (program args) hb hBlock s _ hpc args.length he hh

theorem prepared_memory (power stage next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared power stage next args s).memory=s.memory := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_memory]

theorem prepared_registers (power stage next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared power stage next args s).registers=s.registers := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_reals]

theorem prepared_index (power stage next r : ℕ) (args : List Assignment) (s : MachineState)
    (hOut : ∀ x∈args,r≠destination x) : (prepared power stage next args s).indices r=s.indices r := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  exact run_index_outside args {s with pc:=0} r hOut

theorem inputs_of_frame (NW NV NF wbase vbase fbase B : ℕ) (s t : MachineState)
    (h : Inputs NW NV NF wbase vbase fbase B s)
    (hFrame : ∀ i,29000 ≤ i → i ≤ 29006 → t.indices i=s.indices i) :
    Inputs NW NV NF wbase vbase fbase B t := by
  exact ⟨(hFrame _ (by decide) (by decide)).trans h.modulus_count,
    (hFrame _ (by decide) (by decide)).trans h.denominator_count,
    (hFrame _ (by decide) (by decide)).trans h.numerator_count,
    (hFrame _ (by decide) (by decide)).trans h.modulus,
    (hFrame _ (by decide) (by decide)).trans h.denominator,
    (hFrame _ (by decide) (by decide)).trans h.numerator,
    (hFrame _ (by decide) (by decide)).trans h.arena⟩

theorem saturation_values (power NW NV NF wbase vbase fbase B : ℕ) (s : MachineState)
    (h : Inputs NW NV NF wbase vbase fbase B s) :
    NLABrentKungRawSaturationSetup.Inputs NW NV wbase vbase B
      (prepared power 0 1 saturationAssignments s) := by
  constructor <;> simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,
    saturationAssignments,run,applyAssignment,value,destination,
    h.modulus_count,h.denominator_count,h.modulus,h.denominator,h.arena]

theorem setup_inputs_frame (power stage next NW NV NF wbase vbase fbase B : ℕ)
    (args : List Assignment) (s : MachineState) (h : Inputs NW NV NF wbase vbase fbase B s)
    (hOut : ∀ a∈args,destination a<29000 ∨ 29006<destination a) :
    Inputs NW NV NF wbase vbase fbase B (prepared power stage next args s) := by
  exact inputs_of_frame _ _ _ _ _ _ _ s _ h (fun i hi hu=>prepared_index _ _ _ _ _ _
    (by intro a ha;rcases hOut a ha with h|h <;> omega))

end NLABrentKungRawCommonZeroSetup
end
