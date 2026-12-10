module

/- Source-faithful proof adaptation from BatchedCoreTwoProductSelectionWork.lean for the new CLOSED first-product program. Imported mathematical and existing Core65 proofs receive zero repeated paper credit. -/
public import SpectralRegularisation.Implementation.BatchedCoreTwoProductBuffersWork
public import SpectralRegularisation.Implementation.BatchedCoreFirstKernelPreparationWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreFirstKernelSelection
open NLABatchedCoreFirstKernelCode
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedCoreTwoProductProgram NLABatchedCoreTwoProductData
open NLABatchedCoreTwoProductCache NLABatchedCoreFirstKernelCode
open NLABatchedCoreTwoProductBuffers NLABatchedCoreFirstKernelPreparation
variable {q R : ℕ}

theorem buffers_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (s : MachineState) (hpc : s.pc=address K scheme 3) (hc : Base L s)
    (hChunks : s.indices 1611=chunks L) :
    ∃ t, execute (firstKernelProgram K scheme) 24 s=some t ∧ t.pc=address K scheme 4 ∧
      Base L t ∧ Buffers L t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 18200 ≤ i → t.indices i=s.indices i) := by
  have hKeeps : ∀ a∈bufferAssignments, ¬baseSlot (destination a) := by
    simp [bufferAssignments,destination,baseSlot]
  have hWrites : ∀ a∈bufferAssignments, destination a<18200 := by simp [bufferAssignments,destination]
  obtain ⟨t,he,hp,hc',hm,hr,hi,hh⟩:=assignments_execute K scheme L bufferAssignments 3 4
    (by decide) rfl hKeeps hWrites s hpc hc
  have hc0 : Base L {s with pc:=0} := base_transfer L s _ hc (fun _ _ => rfl)
  have hb:=buffer_values L {s with pc:=0} hc0 hChunks
  refine ⟨t,by simpa [bufferAssignments] using he,hp,hc',?_,hm,hr,hh⟩
  exact buffers_transfer L _ t hb (fun _ _ => congrFun hi _)

theorem choose_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (s : MachineState) (hpc : s.pc=address K scheme 4)
    (hc : Base L s) (hb : Buffers L s) :
    ∃ t, execute (firstKernelProgram K scheme) 14 s=some t ∧ t.pc=address K scheme 7 ∧
      Ready L t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 18200 ≤ i → t.indices i=s.indices i) := by
  have hAt : (firstKernelProgram K scheme)[address K scheme 4]?=
      some (.indexBranchLT 18008 18031 (address K scheme 5) (address K scheme 6)) := by
    rw [program_split K scheme 4 (by decide),←beforeBlocks_length K scheme 4 (by decide)]
    simp [block]
  by_cases hMode : L.mode=0
  · let u : MachineState:={s with pc:=address K scheme 5}
    have hs : execute (firstKernelProgram K scheme) 1 s=some u := by
      simp [execute,step,hpc,hAt,hc.mode_eq,hc.one_eq,hMode,u]
    have hu : Base L u := base_transfer L s u hc (fun _ _ => rfl)
    have hbu : Buffers L u := buffers_transfer L s u hb (fun _ _ => rfl)
    have hKeeps : ∀ a∈lowerAssignments, ¬baseSlot (destination a) := by
      simp [lowerAssignments,destination,baseSlot]
    have hWrites : ∀ a∈lowerAssignments, destination a<18200 := by simp [lowerAssignments,destination]
    obtain ⟨t,he,hp,ht,hm,hr,hi,hh⟩:=assignments_execute K scheme L lowerAssignments 5 7
      (by decide) rfl hKeeps hWrites u rfl hu
    have hu0 : Base L {u with pc:=0} := base_transfer L u _ hu (fun _ _ => rfl)
    have hbu0 : Buffers L {u with pc:=0} := buffers_transfer L u _ hbu (fun _ _ => rfl)
    have choice:=lower_values L {u with pc:=0} hu0 hbu0 hMode
    have hBKeep : ∀ a∈lowerAssignments, ¬bufferSlot (destination a) := by
      simp [lowerAssignments,destination,bufferSlot]
    have hbt:=buffers_run L lowerAssignments {u with pc:=0} hbu0 hBKeep
    refine ⟨t,?_,hp,⟨ht,?_,?_⟩,hm,hr,hh⟩
    · rw [show 14=1+(lowerAssignments.length+1) by rfl,execute_add,hs,Option.bind_some]
      exact he
    · exact buffers_transfer L _ t hbt (fun _ _ => congrFun hi _)
    · exact choice_transfer L _ t choice (fun _ _ => congrFun hi _)
  · let u : MachineState:={s with pc:=address K scheme 6}
    have hModePos : ¬L.mode<1 := by omega
    have hs : execute (firstKernelProgram K scheme) 1 s=some u := by
      simp [execute,step,hpc,hAt,hc.mode_eq,hc.one_eq,hModePos,u]
    have hu : Base L u := base_transfer L s u hc (fun _ _ => rfl)
    have hbu : Buffers L u := buffers_transfer L s u hb (fun _ _ => rfl)
    have hKeeps : ∀ a∈leafAssignments, ¬baseSlot (destination a) := by
      simp [leafAssignments,destination,baseSlot]
    have hWrites : ∀ a∈leafAssignments, destination a<18200 := by simp [leafAssignments,destination]
    obtain ⟨t,he,hp,ht,hm,hr,hi,hh⟩:=assignments_execute K scheme L leafAssignments 6 7
      (by decide) rfl hKeeps hWrites u rfl hu
    have hu0 : Base L {u with pc:=0} := base_transfer L u _ hu (fun _ _ => rfl)
    have hbu0 : Buffers L {u with pc:=0} := buffers_transfer L u _ hbu (fun _ _ => rfl)
    have choice:=leaf_values L {u with pc:=0} hu0 hbu0 hMode
    have hBKeep : ∀ a∈leafAssignments, ¬bufferSlot (destination a) := by
      simp [leafAssignments,destination,bufferSlot]
    have hbt:=buffers_run L leafAssignments {u with pc:=0} hbu0 hBKeep
    refine ⟨t,?_,hp,⟨ht,?_,?_⟩,hm,hr,hh⟩
    · rw [show 14=1+(leafAssignments.length+1) by rfl,execute_add,hs,Option.bind_some]
      exact he
    · exact buffers_transfer L _ t hbt (fun _ _ => congrFun hi _)
    · exact choice_transfer L _ t choice (fun _ _ => congrFun hi _)

end NLABatchedCoreFirstKernelSelection
