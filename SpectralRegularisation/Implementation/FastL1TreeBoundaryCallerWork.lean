module

public import SpectralRegularisation.Implementation.FastL1TreeLeafCorrectWork
public import SpectralRegularisation.Implementation.FastL1TreeParentCorrectWork

@[expose] public section

/-! Fixed-time actual caller bridges for leaf filling and parent boundary
propagation, including exact functional heap effects and complete frames. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeBoundaryCaller
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TreeBoundaryData
  NLAFastL1TreeLeafMachine NLAFastL1TreeParentMachine

theorem leaf_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hp : s.pc=before.length) (source destination : ℕ) (r : Record)
    (hS : s.indices 114470=source) (hD : s.indices 114471=destination)
    (hRead : readRecord s.memory source 0=r) :
    ∃ final,execute (embedProgram before leafProgram after stop) 10 s=some final ∧
      (embedProgram before leafProgram after stop)[final.pc]?=some stop ∧
      final.memory=put s.memory destination 1 (key r) (label r) ∧
      Boundary final.memory destination (some r) ∧
      (∀ a,a<destination ∨ destination+3 ≤ a → final.memory a=s.memory a) ∧
      (∀ i,i<114472 ∨ 114476 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,3 ≤ i → final.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨result,he,hh,hBoundary,hOut,hI,hR⟩:=
    NLAFastL1TreeLeafCorrect.leafProgram_correct initial rfl source destination r hS hD hRead
  have hNative:=NLAFastL1TreeLeafMachine.leaf_execute initial rfl
  have hEq : result=NLAFastL1TreeLeafMachine.written (NLAFastL1TreeLeafMachine.loaded initial):=by
    have hUnique:=he
    rw [hNative] at hUnique
    exact (Option.some.inj hUnique).symm
  have hMemory : result.memory=put s.memory destination 1 (key r) (label r):=by
    rw [hEq]
    exact NLAFastL1TreeLeafCorrect.exact_memory initial source destination r hS hD hRead
  have hStart : relocateState before.length initial=s:=by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hExec:=embedProgram_execute before leafProgram after stop 10 initial result he
  rw [hStart] at hExec
  exact ⟨relocateState before.length result,hExec,
    embedProgram_halt_target before leafProgram after stop result hh,hMemory,hBoundary,hOut,hI,hR⟩

theorem parent_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hp : s.pc=before.length) (left right destination : ℕ) (l r : Option Record)
    (hL : s.indices 114470=left) (hR : s.indices 114471=right) (hD : s.indices 114472=destination)
    (hLeft : Boundary s.memory left l) (hRight : Boundary s.memory right r) :
    ∃ final,execute (embedProgram before parentProgram after stop) 16 s=some final ∧
      (embedProgram before parentProgram after stop)[final.pc]?=some stop ∧
      final.memory=put s.memory destination
        (s.memory (NLAFastL1TreeParentRuntime.sourceFor s))
        (s.memory (NLAFastL1TreeParentRuntime.sourceFor s+1))
        (s.memory (NLAFastL1TreeParentRuntime.sourceFor s+2)) ∧
      Boundary final.memory destination (preferRight l r) ∧
      (∀ a,a<destination ∨ destination+3 ≤ a → final.memory a=s.memory a) ∧
      (∀ i,i<114473 ∨ 114480 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,5 ≤ i → final.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨result,he,hh,hBoundary,hOut,hI,hReal⟩:=
    NLAFastL1TreeParentCorrect.parentProgram_correct initial rfl left right destination l r hL hR hD hLeft hRight
  have hNative:=NLAFastL1TreeParentRuntime.parent_execute initial rfl
  have hEq : result=NLAFastL1TreeParentRuntime.finalState initial:=by
    have hUnique:=he
    rw [hNative] at hUnique
    exact (Option.some.inj hUnique).symm
  have hMemory : result.memory=put s.memory destination
      (s.memory (NLAFastL1TreeParentRuntime.sourceFor s))
      (s.memory (NLAFastL1TreeParentRuntime.sourceFor s+1))
      (s.memory (NLAFastL1TreeParentRuntime.sourceFor s+2)):=by
    rw [hEq]
    have hMem:=NLAFastL1TreeParentCorrect.exact_memory initial
    change (NLAFastL1TreeParentRuntime.finalState initial).memory=put s.memory (s.indices 114472)
      (s.memory (NLAFastL1TreeParentRuntime.sourceFor s))
      (s.memory (NLAFastL1TreeParentRuntime.sourceFor s+1))
      (s.memory (NLAFastL1TreeParentRuntime.sourceFor s+2)) at hMem
    rw [hD] at hMem
    exact hMem
  have hStart : relocateState before.length initial=s:=by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hExec:=embedProgram_execute before parentProgram after stop 16 initial result he
  rw [hStart] at hExec
  exact ⟨relocateState before.length result,hExec,
    embedProgram_halt_target before parentProgram after stop result hh,hMemory,hBoundary,hOut,hI,hReal⟩

end NLAFastL1TreeBoundaryCaller
end
