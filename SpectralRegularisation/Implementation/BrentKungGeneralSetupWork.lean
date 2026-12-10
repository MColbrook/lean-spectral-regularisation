module

public import SpectralRegularisation.Implementation.BrentKungGeneralProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungGeneralSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAExternalUniformMatrixBackend
  NLABrentKungGeneralProgram

structure Inputs (NW NV NF wbase vbase fbase B : ℕ) (s : MachineState) : Prop where
  modulus_count : s.indices 30000=NW
  denominator_count : s.indices 30001=NV
  numerator_count : s.indices 30002=NF
  modulus : s.indices 30003=wbase
  denominator : s.indices 30004=vbase
  numerator : s.indices 30005=fbase
  arena : s.indices 30006=B

theorem setup_execution (backend : UniformBackend) (power stage next : ℕ) (args : List Assignment)
    (hb : stage<9) (hBlock : block backend power stage=call backend power stage next (program args))
    (s : MachineState) (hpc : s.pc=address backend power stage) :
    execute (generalProgram backend power) (args.length+1) s=
      some (prepared backend power stage next args s) := by
  obtain ⟨he,hh,hp⟩:=program_correct args {s with pc:=0} rfl
  exact execute_call backend power stage next (program args) hb hBlock s _ hpc args.length he hh

theorem prepared_memory (backend : UniformBackend) (power stage next : ℕ)
    (args : List Assignment) (s : MachineState) :
    (prepared backend power stage next args s).memory=s.memory := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_memory]

theorem prepared_registers (backend : UniformBackend) (power stage next : ℕ)
    (args : List Assignment) (s : MachineState) :
    (prepared backend power stage next args s).registers=s.registers := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_reals]

theorem prepared_index (backend : UniformBackend) (power stage next r : ℕ)
    (args : List Assignment) (s : MachineState) (hOut : ∀ x∈args,r ≠ destination x) :
    (prepared backend power stage next args s).indices r=s.indices r := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  exact run_index_outside args {s with pc:=0} r hOut

theorem inputs_of_frame (NW NV NF wbase vbase fbase B : ℕ) (s t : MachineState)
    (h : Inputs NW NV NF wbase vbase fbase B s)
    (hFrame : ∀ i,30000 ≤ i → i ≤ 30006 → t.indices i=s.indices i) :
    Inputs NW NV NF wbase vbase fbase B t := by
  exact ⟨(hFrame _ (by decide) (by decide)).trans h.modulus_count,
    (hFrame _ (by decide) (by decide)).trans h.denominator_count,
    (hFrame _ (by decide) (by decide)).trans h.numerator_count,
    (hFrame _ (by decide) (by decide)).trans h.modulus,
    (hFrame _ (by decide) (by decide)).trans h.denominator,
    (hFrame _ (by decide) (by decide)).trans h.numerator,
    (hFrame _ (by decide) (by decide)).trans h.arena⟩

theorem common_values (backend : UniformBackend) (power NW NV NF wbase vbase fbase B : ℕ)
    (s : MachineState) (h : Inputs NW NV NF wbase vbase fbase B s) :
    NLABrentKungRawCommonZeroSetup.Inputs NW NV NF wbase vbase fbase B
      (prepared backend power 0 1 commonAssignments s) := by
  constructor <;> simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,
    commonAssignments,run,applyAssignment,value,destination,
    h.modulus_count,h.denominator_count,h.numerator_count,h.modulus,h.denominator,h.numerator,h.arena]

theorem inverse_values (backend : UniformBackend) (power NW NV NF wbase vbase fbase B e mb CB : ℕ)
    (s : MachineState) (h : Inputs NW NV NF wbase vbase fbase B s)
    (he : s.indices 1=e) (hm : s.indices 16=mb) (hB : s.indices 17=CB) :
    NLABrentKungInverseRepresentativeSetup.Inputs NF NV e fbase vbase mb CB
      (prepared backend power 6 7 inverseAssignments s) := by
  constructor <;> simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,
    inverseAssignments,run,applyAssignment,value,destination,
    h.denominator_count,h.numerator_count,h.denominator,h.numerator,he,hm,hB]

theorem zero_values (backend : UniformBackend) (power CB : ℕ) (s : MachineState)
    (hB : s.indices 17=CB) :
    (prepared backend power 3 5 zeroAssignments s).indices 16=CB ∧
    (prepared backend power 3 5 zeroAssignments s).indices 29300=0 := by
  simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,
    zeroAssignments,run,applyAssignment,value,destination,hB]

theorem one_values (backend : UniformBackend) (power CB : ℕ) (s : MachineState)
    (hB : s.indices 17=CB) :
    (prepared backend power 4 5 oneAssignments s).indices 16=CB ∧
    (prepared backend power 4 5 oneAssignments s).indices 29300=1 := by
  simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,
    oneAssignments,run,applyAssignment,value,destination,hB]

end NLABrentKungGeneralSetup
end
