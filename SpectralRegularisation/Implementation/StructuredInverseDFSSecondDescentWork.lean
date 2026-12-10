module

public import SpectralRegularisation.Implementation.StructuredInverseDFSFirstParentWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSBasicCallsWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSSecondDescent
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseDFSNodeModel NLAStructuredInverseDFSNodeFrames NLAStructuredInverseDFSChildModel
  NLAStructuredInverseDFSRetained NLAStructuredInverseDFSRawFrames NLAStructuredInverseDFSRawFrameClients
  NLAStructuredInverseDFSHalf NLAStructuredInverseDFSDescent NLAStructuredInverseDFSReturnTrace
  NLAStructuredInverseDFSFirstDescent NLAStructuredInverseDFSFirstParent NLAStructuredInverseDFSProgram
  NLAStructuredInverseSchurModel NLAStructuredInverseDFSSchurCall
open scoped ComplexOrder

def secondDescentClock (q R N n w base : ℕ) : ℕ :=
  firstParentClock q R N n w base+NLAStructuredInverseDFSChildCopyProgram.copyClock n w+25

def secondDescentEnd (q R N n w base : ℕ) : ℕ := max (principal N n w base+2*n*n)
  (max (NLAStructuredInverseSchurTrace.workspaceEnd q R (firstData N n w base))
    (inputEnd n w (NLAStructuredInverseDFSLayout.childBase N n w base)))

theorem second_descent_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (N n w base cursor depth : ℕ) (hSize : N=n+n) (s : MachineState)
    (h : Controls N n w base 1 cursor depth s) (hCache : CacheValues N n w base s) (M : CMatrix n)
    (hChildLeft : readRect s.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n*M=1)
    (hChildRight : M*readRect s.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n=1)
    (hDisp : OriginalDisplacement (firstData N n w base) s.memory M)
    (hPositive : (fromBlocks M (readRect s.memory (upper N n w base) n n)
      (readRect s.memory (lower N n w base) n n) (readRect s.memory (lowerRight N n w base) n n)).PosDef)
    (hApart : ∀ i j : Fin n, leftValues (firstData N n w base) s.memory i ≠ rightValues (firstData N n w base) s.memory j)
    (hInjective : Function.Injective (rightValues (firstData N n w base) s.memory)) (hStack : cursor+3 ≤ base) :
    ∃ ticks final, ChainExecution (firstAfterSources scheme) s ticks final ∧ ticks ≤ secondDescentClock q R N n w base ∧
      EntryInputs n w (NLAStructuredInverseDFSLayout.childBase N n w base) (cursor+3) (depth+1) final ∧
      NodeInput n w (NLAStructuredInverseDFSLayout.childBase N n w base) final.memory ∧
      readRect final.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n=
        readRect final.memory (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) n n ∧
      Retained (firstData N n w base) final.memory ∧ RawFrame (firstData N n w base) s.memory final.memory ∧
      readRect final.memory (principal N n w base) n n=readRect s.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n ∧
      (∀ i < 3, final.memory (cursor+i)=([N,2,n].getD i 0 : ℝ)) ∧
      (∀ x, (x < inputEnd N w base ∨ secondDescentEnd q R N n w base ≤ x) →
        (x < cursor ∨ cursor+3 ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨tParent,parent,heParent,htParent,hSource,hRetained,hRaw,hKParent,hCoreParent,hCacheParent,hmParent,hiCoreParent,hiParent,hrParent⟩ :=
    first_parent_trace scheme hq N n w base hSize s h.toCoreInputs hCache M hChildLeft hChildRight hDisp hPositive hApart hInjective
  have hControlsParent := Controls.transfer_core N n w base 1 cursor depth h (by intro i hlo hhi;exact hiCoreParent i hlo (by omega))
  obtain ⟨tCopy,copied,heCopy,htCopy,hViews,hCoreCopy,hCacheCopy,hmCopy,hiCoreCopy,hiCopy,hrCopy⟩ :=
    NLAStructuredInverseDFSChildCopyFold.child_copy_trace N n w base hSize true parent hCoreParent hCacheParent
  have hChild := copied_node_certificate N n w base true parent.memory copied.memory hSource hViews
  have hControlsCopy := Controls.transfer_core N n w base 1 cursor depth hControlsParent (by intro i hlo hhi;exact hiCoreCopy i hlo (by omega))
  let staged := run (stageArguments 2) {copied with pc:=0}
  obtain ⟨heStage,hhStage,hpStage⟩ := program_correct (stageArguments 2) {copied with pc:=0} rfl
  have hStaged := stage_controls N n w base 1 2 cursor depth copied hControlsCopy
  have hCacheStaged := stage_cache N n w base 2 copied hCacheCopy
  obtain ⟨final,heDescent,hFinal,hWords,hmDescent,hiDescent,hrDescent⟩ :=
    descent_trace N n w base 2 cursor depth staged hStaged hCacheStaged
  have hStop : secondInverse N n w base ≤ NLAStructuredInverseDFSLayout.childBase N n w base := by
    dsimp only [NLAStructuredInverseDFSLayout.childBase]
    omega
  have hFirst : firstBase N n w base ≤ secondInverse N n w base := by
    dsimp only [secondInverse,firstData,NLAStructuredInverseSchurProgram.liveEnd,NLAStructuredInverseSchurProgram.schurBase,
      NLAStructuredInverseSchurProgram.correction,NLAStructuredInverseSchurProgram.lowerSolve,
      NLAStructuredInverseSchurProgram.upperSolve,NLAStructuredInverseSchurProgram.schurV,
      NLAStructuredInverseSchurProgram.schurU,NLAStructuredInverseSchurProgram.rightFactor,NLAStructuredInverseSchurProgram.leftFactor]
    omega
  have hBaseChild : base ≤ NLAStructuredInverseDFSLayout.childBase N n w base := by rw [childBase_formula];omega
  have hHigh (x : ℕ) (hx : base ≤ x) : final.memory x=copied.memory x :=
    (hmDescent x (Or.inr (by omega))).trans (congrFun (run_memory (stageArguments 2) _) x)
  have hInterval (x : ℕ) (hlo : base ≤ x) (hhi : x < secondInverse N n w base) : final.memory x=parent.memory x :=
    (hHigh x hlo).trans (hmCopy x (Or.inl (hhi.trans_le hStop)))
  have hRetFrame := RetainedFrame.from_interval (firstData N n w base) parent.memory final.memory base
    (secondInverse N n w base) (first_retained_bounds N n w base hSize) hInterval
  have hRetFinal := Retained.transfer (firstData N n w base) parent.memory final.memory hRetained hRetFrame
  have hRawFinal := RawFrame.from_interval (firstData N n w base) parent.memory final.memory base
    (firstBase N n w base) (first_raw_bounds N n w base hSize)
    (by intro x hlo hhi;exact hInterval x hlo (hhi.trans_le hFirst))
  have hKBounds := first_retained_bounds N n w base hSize (principal N n w base,2*n*n)
    (by simp [retainedSpans,inputSpans,firstData])
  have hKFinal := (NLAStructuredInverseDFSPreparedNode.readRect_interval_frame parent.memory final.memory base (principal N n w base) n n
    (secondInverse N n w base) hKBounds.1 hKBounds.2 hInterval).trans hKParent
  have hChildFinal := NodeInput.high_transfer n w (NLAStructuredInverseDFSLayout.childBase N n w base)
    copied.memory final.memory hChild (by intro x hx;exact hHigh x (hBaseChild.trans hx))
  have hCopiedA := hViews 0 (by simp [NLAStructuredInverseDFSChildCopyProgram.steps])
  change readRect copied.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n=
    readRect parent.memory (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) n n at hCopiedA
  have hReadChildA := readRect_high_frame copied.memory final.memory
    (NLAStructuredInverseDFSLayout.childBase N n w base) (NLAStructuredInverseDFSLayout.childBase N n w base) n n le_rfl
    (by intro x hx;exact hHigh x (hBaseChild.trans hx))
  have hSB := first_retained_bounds N n w base hSize
    (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base),2*n*n) (by simp [retainedSpans,firstData])
  have hReadS := NLAStructuredInverseDFSPreparedNode.readRect_interval_frame parent.memory final.memory base
    (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) n n (secondInverse N n w base) hSB.1 hSB.2 hInterval
  have hChildAFinal := hReadChildA.trans (hCopiedA.trans hReadS.symm)
  have hStageTrace := ChainExecution.cons (program (stageArguments 2)) [] copied staged staged 1 0 heStage hhStage (ChainExecution.nil staged)
  have hAll := NLAMatrixLinearForms.chainExecution_append (NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append heParent heCopy) hStageTrace) heDescent
  refine ⟨tParent+tCopy+2+23,final,?_,by unfold secondDescentClock;omega,?_,hChildFinal,hChildAFinal,hRetFinal,
    RawFrame.trans (firstData N n w base) s.memory parent.memory final.memory hRaw hRawFinal,hKFinal,hWords,?_,?_,?_⟩
  · simpa only [firstAfterSources,firstParentSources,schurCallSources,List.append_assoc] using hAll
  · exact ⟨hFinal.dimension,hFinal.width,hFinal.base_eq,hFinal.cursor_eq,hFinal.depth_eq,hFinal.stage_eq,hFinal.zero,hFinal.one,hFinal.two⟩
  · intro x hx hOutside
    have hBounds : inputEnd N w base ≤ firstBase N n w base ∧ inputEnd N w base ≤ NLAStructuredInverseDFSLayout.childBase N n w base := by
      have hLay := (firstData_layout N n w base hSize).1
      change inputEnd N w base+2*n*n ≤ firstBase N n w base at hLay
      constructor <;> omega
    have hOutCopy : x < principal N n w base ∨ principal N n w base+2*n*n ≤ x := by dsimp [principal,secondDescentEnd] at *;omega
    have hOutParent : x < firstBase N n w base ∨ NLAStructuredInverseSchurTrace.workspaceEnd q R (firstData N n w base) ≤ x := by
      dsimp [secondDescentEnd] at hx
      omega
    have hOutChild : x < NLAStructuredInverseDFSLayout.childBase N n w base ∨ inputEnd n w (NLAStructuredInverseDFSLayout.childBase N n w base) ≤ x := by
      dsimp [secondDescentEnd] at hx
      omega
    exact (hmDescent x hOutside).trans ((congrFun (run_memory (stageArguments 2) _) x).trans
      ((hmCopy x hOutChild).trans (hmParent x hOutCopy hOutParent)))
  · intro i hlo
    apply (hiDescent i hlo).trans
    apply (run_index_outside (stageArguments 2) {copied with pc:=0} i ?_).trans
    exact (hiCopy i hlo).trans (hiParent i hlo)
    simp [stageArguments,destination]
    omega
  · intro i hlo
    exact (hrDescent i (by omega)).trans ((congrFun (run_reals (stageArguments 2) _) i).trans
      ((hrCopy i (by omega)).trans (hrParent i hlo)))

end NLAStructuredInverseDFSSecondDescent
