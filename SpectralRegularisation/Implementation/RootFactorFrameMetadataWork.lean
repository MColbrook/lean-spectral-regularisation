module

public import SpectralRegularisation.Implementation.RootFactorFrameProgramWork

@[expose] public section

/-! Actual ordinary-input frame materialization with all memory writes and
control transfers charged. Factor words below the new frame are preserved. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFactorFrame
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootRecursiveFrames
  NLAUniformMatrixScheduler

theorem frameProgram_correct_with_metadata (m b source arena top phase B k Fo Go tag front : ℕ)
    (initial : MachineState) (hpc : initial.pc=0)
    (hCache : ParentCache m b source arena top phase initial)
    (hB : initial.indices 33309=B) (hK : initial.indices 32009=k)
    (hFo : initial.indices 32040=Fo) (hGo : initial.indices 32041=Go)
    (hTag : initial.indices 32011=tag) (hFront : initial.indices 32044=front) :
    ∃ final,execute frameProgram 79 initial=some final ∧ Halted frameProgram final ∧
      final.pc=79 ∧ final.indices 5=front+18 ∧ final.indices 33510=front ∧
      (∀ i < 16,final.memory (front+i)=
        ((savedWords m b source arena top phase B k Fo Go tag).getD i 0:ℝ)) ∧
      final.memory (front+16)=initial.registers 6100 ∧
      final.memory (front+17)=initial.registers 6101 ∧
      (∀ x,x < front ∨ front+18 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,24 ≤ i → i≠33510 → final.indices i=initial.indices i) ∧
      (∀ i,40000 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=initial.registers i) := by
  let r1:=run captureAssignments {initial with pc:=0}
  obtain ⟨hRun1,hHalt1,hPc1⟩:=program_correct captureAssignments {initial with pc:=0} rfl
  have hWords1:=capture_words m b source arena top phase B k Fo Go tag {initial with pc:=0}
    hCache hB hK hFo hGo hTag
  have hPtr1 : r1.indices 5=front := (capture_pointers {initial with pc:=0}).1.trans hFront
  have hFrame1 : r1.indices 33510=front := (capture_pointers {initial with pc:=0}).2.trans hFront
  have hMem1 : r1.memory=initial.memory := run_memory captureAssignments {initial with pc:=0}
  have hReals1 : r1.registers=initial.registers := run_reals captureAssignments {initial with pc:=0}
  let r2:=centreSaved {r1 with pc:=0}
  obtain ⟨hRun2,hHalt2⟩:=centre_execute {r1 with pc:=0} rfl
  have hPtr2 : r2.indices 5=front := hPtr1
  obtain ⟨r3,hRun3,hHalt3,hPc3,hPtr3,hWords3,hMem3,hIndex3,hReal3⟩:=
    NLANaturalStackFrames.pushProgram_correct 16 front {r2 with pc:=0} rfl hPtr2
  let r4:=NLARootRecursiveFrames.savePrecisionResult {r3 with pc:=0}
  obtain ⟨hRun4,hHalt4⟩:=NLARootRecursiveFrames.savePrecision_execute {r3 with pc:=0} rfl
  obtain ⟨hMem4,hIndex4,hReal4⟩:=NLARootRecursiveFrames.savePrecision_frames {r3 with pc:=0}
  have hTrace : ChainExecution frameSources initial 79 r4 := by
    exact ChainExecution.cons _ _ _ _ _ _ _ hRun1 hHalt1
      (ChainExecution.cons _ _ _ _ _ _ _ hRun2 hHalt2
      (ChainExecution.cons _ _ _ _ _ _ _ hRun3 hHalt3
      (ChainExecution.cons _ _ _ _ _ _ _ hRun4 hHalt4 (ChainExecution.nil r4))))
  let final : MachineState:={r4 with pc:=79}
  have hInitial : {initial with pc:=0}=initial := by rw [←hpc]
  have hAll : execute frameProgram 79 initial=some final := by
    have h:=chainExecution_compile hTrace [] [.halt] 79
    simpa [frameProgram,frameSources,hInitial,final] using h
  have hSavedRe3 : r3.registers 250=initial.registers 6100 := by
    exact (hReal3 250 (by decide)).trans (by simp [r2,centreSaved,hReals1])
  have hSavedIm3 : r3.registers 251=initial.registers 6101 := by
    exact (hReal3 251 (by decide)).trans (by simp [r2,centreSaved,hReals1])
  refine ⟨final,hAll,frame_halted final rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hPtr3,Nat.add_assoc,show 16+2=18 from rfl] using
      (NLARootRecursiveFrames.savePrecision_words {r3 with pc:=0}).2.2
  · exact (hIndex4 33510 (by decide)).trans ((hIndex3 33510 (by decide) (by decide)).trans hFrame1)
  · intro i hi
    change r4.memory _=_
    rw [hMem4 _ (Or.inl (by rw [hPtr3];omega)),hWords3 i hi]
    exact congrArg (fun n : ℕ => (n:ℝ)) (hWords1 i hi)
  · have h:=(NLARootRecursiveFrames.savePrecision_words {r3 with pc:=0}).1
    change r4.memory (r3.indices 5)=r3.registers 250 at h
    rw [hPtr3] at h
    exact h.trans hSavedRe3
  · have h:=(NLARootRecursiveFrames.savePrecision_words {r3 with pc:=0}).2.1
    change r4.memory (r3.indices 5+1)=r3.registers 251 at h
    simpa only [hPtr3,Nat.add_assoc,show 16+1=17 from rfl,hSavedIm3] using h
  · intro x hx
    have hOut3 : x < front ∨ front+16 ≤ x := by rcases hx with hx|hx <;> omega
    have hOut4 : x < r3.indices 5 ∨ r3.indices 5+2 ≤ x := by
      rw [hPtr3];rcases hx with hx|hx <;> omega
    exact (hMem4 x hOut4).trans ((hMem3 x hOut3).trans (congrFun hMem1 x))
  · intro i hi hNotFrame
    have hCapture : r1.indices i=initial.indices i := by
      by_cases hZero : i=33310
      · subst i
        have hZ1 : r1.indices 33310=0 := by simp [r1,captureAssignments,run,applyAssignment,value,destination]
        have hZ : initial.indices 33310=0 := hCache.2.2.2.2.2.2
        exact hZ1.trans hZ.symm
      · exact capture_frame {initial with pc:=0} i (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)
    exact (hIndex4 i (by omega)).trans ((hIndex3 i (by omega) (by omega)).trans hCapture)
  · intro i hi
    exact (hIndex4 i (by omega)).trans ((hIndex3 i (by omega) (by omega)).trans
      (capture_frame {initial with pc:=0} i (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)))
  · intro i hi
    exact (congrFun hReal4 i).trans ((hReal3 i (by omega)).trans
      ((centre_frame {r1 with pc:=0}).2.2 i hi |>.trans (congrFun hReals1 i)))

end NLARootFactorFrame
end
