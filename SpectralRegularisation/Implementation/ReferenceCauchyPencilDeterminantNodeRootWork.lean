module

public import SpectralRegularisation.Implementation.ReferenceCauchyPencilDeterminantNodeProgramWork

@[expose] public section

/-! Ordinary one-node determinant/evaluation controller. This is a local
executable stage, not yet the complete node sweep or charpoly frontend. -/
noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilDeterminantNode
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree

def prepared (s : MachineState) : MachineState :=
  callResult 0 1 (run assignments {s with pc:=0})

theorem prepared_execute (s : MachineState) (hp : s.pc=address 0) :
    execute nodeProgram 5 s=some (prepared s) := by
  have h:=program_correct assignments {s with pc:=0} rfl
  exact execute_call 0 1 (program assignments) (by decide) rfl s _ hp 4 h.1 h.2.1

theorem prepared_inputs (s : MachineState) :
    (prepared s).indices 0=s.indices 43200 ∧
    (prepared s).indices 15=s.indices 43201 ∧
    (prepared s).indices 17=s.indices 43202 ∧
    (∀ i,43206 ≤ i → (prepared s).indices i=s.indices i) ∧
    (prepared s).memory=s.memory ∧ (prepared s).registers=s.registers := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [prepared,callResult,relocateState,NLAToomDFSController.jumpState,
      assignments,run,applyAssignment,destination,value]
  · simp [prepared,callResult,relocateState,NLAToomDFSController.jumpState,
      assignments,run,applyAssignment,destination,value]
  · simp [prepared,callResult,relocateState,NLAToomDFSController.jumpState,
      assignments,run,applyAssignment,destination,value]
  · intro i hi
    simp only [prepared,callResult,relocateState,NLAToomDFSController.jumpState]
    apply run_index_outside
    simp [assignments,destination,show i≠43205 by omega,
      show i≠0 by omega,show i≠15 by omega,show i≠17 by omega]
  · exact run_memory assignments {s with pc:=0}
  · exact run_reals assignments {s with pc:=0}

theorem prepared_original_inputs (s : MachineState) (i : ℕ) (hi : 43200 ≤ i) (hne : i≠43205) :
    (prepared s).indices i=s.indices i := by
  simp only [prepared,callResult,relocateState,NLAToomDFSController.jumpState]
  apply run_index_outside
  simp [assignments,destination,hne,show i≠0 by omega,show i≠15 by omega,show i≠17 by omega]

theorem nodeProgram_correct (k source arena p0 output : ℕ) (s : MachineState)
    (hp : s.pc=0) (hK : s.indices 43200=k) (hS : s.indices 43201=source)
    (hA : s.indices 43202=arena) (hP : s.indices 43203=p0) (hO : s.indices 43204=output)
    (hMatrix : source+2*k*k≤output) (hP0 : p0+2≤output) (hBefore : output+2≤arena) :
    ∃ ticks final,execute nodeProgram ticks s=some final ∧ Halted nodeProgram final ∧
      ticks≤NLAExactPivotDeterminantDraft.clock k+20 ∧
      readComplex final.memory output 0=
        (NLAExactPivotDeterminantDraft.sourceMatrix k source s.memory).det*
          readComplex s.memory p0 0 ∧
      (∀ x,(x<output ∨ output+2≤x) → (x<arena ∨ arena+2*k*k≤x) → final.memory x=s.memory x) ∧
      (∀ i,43300 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → final.registers i=s.registers i) := by
  let u:=prepared s
  have hu:=prepared_inputs s
  have hU : execute nodeProgram 5 s=some u := prepared_execute s hp
  obtain ⟨td,raw,hD,hDH,hClock,_hDomain,hValue,_hCount,_hOut,_hFront,hMemory,hIndex,hReal⟩:=
    NLAExactPivotDeterminantDraft.determinantStandalone k source arena {u with pc:=0}
      rfl (hu.1.trans hK) (hu.2.1.trans hS) (hu.2.2.1.trans hA) (by omega)
  let v:=callResult 1 2 raw
  have hV : execute nodeProgram (td+1) u=some v :=
    execute_call 1 2 NLAExactPivotDeterminantDraft.determinantProgram (by decide) rfl u raw rfl td hD hDH
  have hOriginal (i : ℕ) (hi : 43200 ≤ i) (hne : i≠43205) : v.indices i=s.indices i :=
    (hIndex i (by omega)).trans (prepared_original_inputs s i hi hne)
  have hVOut : v.indices 43204=output := (hOriginal _ (by omega) (by decide)).trans hO
  have hVP0 : v.indices 43203=p0 := (hOriginal _ (by omega) (by decide)).trans hP
  have hVMemory (x : ℕ) (hx : x<arena ∨ arena+2*k*k≤x) : v.memory x=s.memory x :=
    (hMemory x hx).trans (congrFun hu.2.2.2.2.1 x)
  have hP0Read : readComplex v.memory p0 0=readComplex s.memory p0 0 := by
    simp only [readComplex,Nat.mul_zero,Nat.add_zero]
    rw [hVMemory p0 (Or.inl (by omega)),hVMemory (p0+1) (Or.inl (by omega))]
  have hDet : (⟨v.registers 8,v.registers 9⟩:ℂ)=
      (NLAExactPivotDeterminantDraft.sourceMatrix k source s.memory).det := by
    simpa only [v,callResult,relocateState,NLAToomDFSController.jumpState,u,hu.2.2.2.2.1] using hValue
  let w:=NLAReferenceCauchyPencilDeterminantStore.stored {v with pc:=0}
  let final:=callResult 2 3 w
  have hW : execute nodeProgram 14 v=some final :=
    execute_call 2 3 NLAReferenceCauchyPencilDeterminantStore.storeProgram (by decide) rfl v w rfl 13
      (NLAReferenceCauchyPencilDeterminantStore.storeProgram_execute _ rfl)
      (NLAReferenceCauchyPencilDeterminantStore.stored_halted _)
  refine ⟨5+(td+1)+14,final,?_,node_halted _ rfl,by omega,?_,?_,?_,?_⟩
  · rw [execute_add,execute_add,hU,Option.bind_some,hV,Option.bind_some];exact hW
  · have hv:=NLAReferenceCauchyPencilDeterminantStore.stored_value {v with pc:=0}
    change readComplex final.memory (v.indices 43204) 0=
      (⟨v.registers 8,v.registers 9⟩:ℂ)*readComplex v.memory (v.indices 43203) 0 at hv
    simpa only [hVOut,hVP0,hDet,hP0Read] using hv
  · intro x hx ha
    have hRe : x≠v.indices 43204 := by rw [hVOut];omega
    have hIm : x≠v.indices 43204+1 := by rw [hVOut];omega
    exact (NLAReferenceCauchyPencilDeterminantStore.stored_frame {v with pc:=0} x hRe hIm).trans
      (hVMemory x ha)
  · intro i hi
    exact (NLAReferenceCauchyPencilDeterminantStore.stored_indices {v with pc:=0} i
      (by omega) (by omega) (by omega)).trans ((hIndex i (by omega)).trans (hu.2.2.2.1 i (by omega)))
  · intro i hi
    exact (NLAReferenceCauchyPencilDeterminantStore.stored_reals {v with pc:=0} i (by omega)).trans
      ((hReal i hi).trans (congrFun hu.2.2.2.2.2 i))

theorem nodeProgram_in_caller (before after : Program) (stop : Instruction)
    (k source arena p0 output : ℕ) (s : MachineState)
    (hp : s.pc=before.length) (hK : s.indices 43200=k) (hS : s.indices 43201=source)
    (hA : s.indices 43202=arena) (hP : s.indices 43203=p0) (hO : s.indices 43204=output)
    (hMatrix : source+2*k*k≤output) (hP0 : p0+2≤output) (hBefore : output+2≤arena) :
    ∃ ticks final,execute (embedProgram before nodeProgram after stop) ticks s=some final ∧
      (embedProgram before nodeProgram after stop)[final.pc]?=some stop ∧
      ticks≤NLAExactPivotDeterminantDraft.clock k+20 ∧
      readComplex final.memory output 0=
        (NLAExactPivotDeterminantDraft.sourceMatrix k source s.memory).det*readComplex s.memory p0 0 ∧
      (∀ x,(x<output ∨ output+2≤x) → (x<arena ∨ arena+2*k*k≤x) → final.memory x=s.memory x) ∧
      (∀ i,43300 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → final.registers i=s.registers i) := by
  let start : MachineState:={s with pc:=0}
  obtain ⟨ticks,raw,hRun,hHalt,hClock,hValue,hMemory,hIndex,hReal⟩:=
    nodeProgram_correct k source arena p0 output start rfl hK hS hA hP hO hMatrix hP0 hBefore
  have hStart : relocateState before.length start=s := by
    simp only [relocateState,start,Nat.add_zero,Nat.zero_add]
    rw [←hp]
  have hEmbed:=embedProgram_execute before nodeProgram after stop ticks start raw hRun
  rw [hStart] at hEmbed
  exact ⟨ticks,relocateState before.length raw,hEmbed,embedProgram_halt_target before nodeProgram after stop raw hHalt,
    hClock,hValue,hMemory,hIndex,hReal⟩

end NLAReferenceCauchyPencilDeterminantNode
