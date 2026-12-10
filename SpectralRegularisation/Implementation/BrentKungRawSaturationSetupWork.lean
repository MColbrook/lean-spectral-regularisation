module

public import SpectralRegularisation.Implementation.BrentKungRawSaturationProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawSaturationSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABrentKungRawSaturationProgram

structure Inputs (NW NV wbase vbase B : ℕ) (s : MachineState) : Prop where
  modulus_count : s.indices 27000=NW
  base_count : s.indices 27001=NV
  modulus_base : s.indices 27002=wbase
  base_base : s.indices 27003=vbase
  arena : s.indices 27004=B

theorem setup_execution (power stage next : ℕ) (args : List Assignment)
    (hb : stage < 10) (hBlock : block power stage=call power stage next (program args))
    (s : MachineState) (hpc : s.pc=address power stage) :
    execute (saturationProgram power) (args.length+1) s=some (prepared power stage next args s) := by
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

theorem inputs_of_frame (NW NV wbase vbase B : ℕ) (s t : MachineState)
    (h : Inputs NW NV wbase vbase B s)
    (hFrame : ∀ i,27000 ≤ i → i ≤ 27004 → t.indices i=s.indices i) :
    Inputs NW NV wbase vbase B t := by
  exact ⟨(hFrame 27000 (by decide) (by decide)).trans h.modulus_count,
    (hFrame 27001 (by decide) (by decide)).trans h.base_count,
    (hFrame 27002 (by decide) (by decide)).trans h.modulus_base,
    (hFrame 27003 (by decide) (by decide)).trans h.base_base,
    (hFrame 27004 (by decide) (by decide)).trans h.arena⟩

theorem power_values (NW NV wbase vbase B : ℕ) (s : MachineState)
    (h : Inputs NW NV wbase vbase B s) :
    (run powerAssignments s).indices 23000=NW ∧ (run powerAssignments s).indices 23001=NV ∧
    (run powerAssignments s).indices 23002=wbase ∧ (run powerAssignments s).indices 23003=vbase ∧
    (run powerAssignments s).indices 23004=B := by
  simpa only [h.modulus_count,h.base_count,h.modulus_base,h.base_base,h.arena] using
    (show (run powerAssignments s).indices 23000=s.indices 27000 ∧
      (run powerAssignments s).indices 23001=s.indices 27001 ∧
      (run powerAssignments s).indices 23002=s.indices 27002 ∧
      (run powerAssignments s).indices 23003=s.indices 27003 ∧
      (run powerAssignments s).indices 23004=s.indices 27004 by
      simp [powerAssignments,run,applyAssignment,value,destination])

theorem gcd_values (d B pb front : ℕ) (s : MachineState)
    (hd : s.indices 0=d) (hB : s.indices 18=B) (hCount : s.indices 19=d+1)
    (hp : s.indices 16=pb) (hf : s.indices 17=front) :
    (run gcdAssignments s).indices 2000=d+1 ∧ (run gcdAssignments s).indices 2001=d ∧
    (run gcdAssignments s).indices 2002=B ∧ (run gcdAssignments s).indices 2003=pb ∧
    (run gcdAssignments s).indices 2004=front ∧
    (run gcdAssignments s).indices 27100=d ∧ (run gcdAssignments s).indices 27101=d+1 ∧
    (run gcdAssignments s).indices 27102=B ∧ (run gcdAssignments s).indices 27103=pb ∧
    (run gcdAssignments s).indices 27104=front := by
  simp [gcdAssignments,run,applyAssignment,value,destination,hd,hB,hCount,hp,hf]

theorem normalization_values (power P wb : ℕ) (s : MachineState)
    (hP : s.indices 1024=P) (hWb : s.indices 1026=wb) :
    (run (normalizationAssignments power) s).indices 0=P ∧
    (run (normalizationAssignments power) s).indices 15=wb+2*P ∧
    (run (normalizationAssignments power) s).indices 27108=wb+2*P ∧
    (run (normalizationAssignments power) s).indices 27109=P ∧
    (run (normalizationAssignments power) s).indices 27110=wb+10*P+NLAToomRootExecution.scratchWords (2^power) P := by
  simp [normalizationAssignments,run,applyAssignment,value,destination,hP,hWb,NLAToomRootExecution.scratchWords]
  constructor <;> ring

end NLABrentKungRawSaturationSetup
end
