module

public import SpectralRegularisation.Implementation.BrentKungLaurentRowProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentRowSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABrentKungLaurentRowProgram

theorem setup_execution (radix b : ℕ) (args : List Assignment) (hb : b<11)
    (hBlock : block radix b=call radix b (program args)) (s : MachineState)
    (hpc : s.pc=address radix b) :
    execute (rowProgram radix) (args.length+1) s=some (prepared radix b args s) := by
  obtain ⟨he,hh,hp⟩ := program_correct args {s with pc := 0} rfl
  exact execute_call radix b (program args) hb hBlock s _ hpc args.length he hh

theorem prepared_memory (radix b : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared radix b args s).memory=s.memory := run_memory args {s with pc := 0}

theorem prepared_registers (radix b : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared radix b args s).registers=s.registers := run_reals args {s with pc := 0}

theorem prepared_index (radix b r : ℕ) (args : List Assignment) (s : MachineState)
    (hOut : ∀ a∈args,r≠destination a) :
    (prepared radix b args s).indices r=s.indices r :=
  run_index_outside args {s with pc := 0} r hOut

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem initial_values (radix : ℕ) (s : MachineState) :
    (run (initialAssignments radix) s).indices 2500=s.indices 2900 ∧
    (run (initialAssignments radix) s).indices 2501=s.indices 2903 ∧
    (run (initialAssignments radix) s).indices 2502=s.indices 2901 ∧
    (run (initialAssignments radix) s).indices 2503=s.indices 2902 ∧
    (run (initialAssignments radix) s).indices 2504=s.indices 2907 ∧
    (run (initialAssignments radix) s).indices 2505=modularWorkspace (s.indices 2900) (s.indices 2907) ∧
    (run (initialAssignments radix) s).indices 2924=modularWorkspace (s.indices 2900) (s.indices 2907) ∧
    (run (initialAssignments radix) s).indices 2925=reversedBase radix (s.indices 2900) (s.indices 2907) ∧
    (run (initialAssignments radix) s).indices 2926=paddedBase radix (s.indices 2900) (s.indices 2907) ∧
    (run (initialAssignments radix) s).indices 2927=productBase radix (s.indices 2900) (s.indices 2905) (s.indices 2907) ∧
    (run (initialAssignments radix) s).indices 2930=
      productBase radix (s.indices 2900) (s.indices 2905) (s.indices 2907)+4*s.indices 2905 ∧
    (run (initialAssignments radix) s).indices 2940=
      workspaceEnd radix (s.indices 2900) (s.indices 2905) (s.indices 2907) := by
  simp [initialAssignments,run,applyAssignment,value,destination,modularWorkspace,reversedBase,paddedBase,
    productBase,workspaceEnd,NLABrentKungModularProductProgram.workspaceEnd,
    NLAToomRootExecution.scratchWords,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,
    Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem reverse_values (s : MachineState) :
    (run reverseAssignments s).indices 0=s.indices 2900 ∧
    (run reverseAssignments s).indices 15=s.indices 2907 ∧
    (run reverseAssignments s).indices 16=s.indices 2925 := by
  simp [reverseAssignments,run,applyAssignment,value,destination]

theorem pad_values (s : MachineState) :
    (run padAssignments s).indices 0=s.indices 2905 ∧
    (run padAssignments s).indices 1=s.indices 2900 ∧
    (run padAssignments s).indices 16=s.indices 2925 ∧
    (run padAssignments s).indices 17=s.indices 2926 := by
  simp [padAssignments,run,applyAssignment,value,destination]

theorem product_values (s : MachineState) :
    (run productAssignments s).indices 0=s.indices 2905 ∧
    (run productAssignments s).indices 1=s.indices 2905 ∧
    (run productAssignments s).indices 15=s.indices 2926 ∧
    (run productAssignments s).indices 16=s.indices 2904 ∧
    (run productAssignments s).indices 17=s.indices 2927 ∧
    (run productAssignments s).indices 18=s.indices 2930 := by
  simp [productAssignments,run,applyAssignment,value,destination]

theorem crop_values (s : MachineState) :
    (run cropAssignments s).indices 0=s.indices 2900 ∧
    (run cropAssignments s).indices 1=s.indices 2900 ∧
    (run cropAssignments s).indices 16=s.indices 2927 ∧
    (run cropAssignments s).indices 17=s.indices 2906 := by
  simp [cropAssignments,run,applyAssignment,value,destination]

theorem return_values (s : MachineState) :
    (run returnAssignments s).indices 0=s.indices 2900 ∧
    (run returnAssignments s).indices 16=s.indices 2906 ∧
    (run returnAssignments s).indices 17=s.indices 2940 := by
  simp [returnAssignments,run,applyAssignment,value,destination]

structure Cache (radix e P B : ℕ) (s : MachineState) : Prop where
  modular : s.indices 2924=modularWorkspace e B
  reversed : s.indices 2925=reversedBase radix e B
  padded : s.indices 2926=paddedBase radix e B
  product : s.indices 2927=productBase radix e P B
  scratch : s.indices 2930=productBase radix e P B+4*P
  finish : s.indices 2940=workspaceEnd radix e P B

theorem Cache.transfer (radix e P B : ℕ) {s t : MachineState} (h : Cache radix e P B s)
    (hFrame : ∀ r,2900≤r → t.indices r=s.indices r) : Cache radix e P B t :=
  ⟨(hFrame 2924 (by decide)).trans h.modular,(hFrame 2925 (by decide)).trans h.reversed,
    (hFrame 2926 (by decide)).trans h.padded,(hFrame 2927 (by decide)).trans h.product,
    (hFrame 2930 (by decide)).trans h.scratch,(hFrame 2940 (by decide)).trans h.finish⟩

theorem workspaceEnd_expansion (radix e P B : ℕ) :
    workspaceEnd radix e P B=B+(335*radix+56)*e+(67*radix+6)*P := by
  unfold workspaceEnd productBase paddedBase reversedBase modularWorkspace
    NLABrentKungModularProductProgram.workspaceEnd NLAToomRootExecution.scratchWords
  ring

theorem workspaceEnd_le_linear (radix e P B : ℕ) (hP : P≤4*e) :
    workspaceEnd radix e P B≤B+(603*radix+80)*e := by
  rw [workspaceEnd_expansion]
  have h := Nat.mul_le_mul_left (67*radix+6) hP
  nlinarith only [h]

theorem reversed_before_end (radix e P B : ℕ) :
    reversedBase radix e B+2*e≤workspaceEnd radix e P B := by
  unfold workspaceEnd productBase paddedBase
  omega

theorem modular_before_reversed (radix e B : ℕ) :
    modularWorkspace e B≤reversedBase radix e B := by
  unfold reversedBase NLABrentKungModularProductProgram.workspaceEnd
  omega

end NLABrentKungLaurentRowSetup
