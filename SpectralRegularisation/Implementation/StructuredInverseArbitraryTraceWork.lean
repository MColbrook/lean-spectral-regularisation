module

public import SpectralRegularisation.Implementation.StructuredInverseArbitraryPreparedWork
public import SpectralRegularisation.Implementation.StructuredInverseArbitraryCropWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseArbitraryTrace
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseArbitraryProgram NLAStructuredInverseArbitraryLayout
  NLAStructuredInverseArbitraryArguments NLAStructuredInverseArbitraryPrepared
  NLAStructuredInverseArbitraryCrop NLAStructuredInverseRawInput NLARectangularCropRoot

/-- The whole ordinary-input execution computes capacity, materializes the
same-width padded displacement data, runs the counted inverse DFS and crops
back to the original order. Arrays and output may alias before allocation.
No prepared inverse, recursion trace, pivot or allocator witness is input. -/
theorem root_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w a u v nodes output : ℕ) (hw : 1 ≤ w) (s : MachineState)
    (h : Inputs n w a u v nodes output s) (hRaw : RawInput n w a u v nodes s.memory) :
    ∃ ticks final, ChainExecution (sources scheme) s ticks final ∧ ticks ≤ clock q R n w ∧
      readRect final.memory output n n*readRect s.memory a n n=1 ∧
      readRect s.memory a n n*readRect final.memory output n n=1 ∧
      (∃ stop, rawEnd n w a u v nodes output ≤ stop ∧
        ∀ x, (x<output ∨ output+2*n*n ≤ x) →
          (x<rawEnd n w a u v nodes output ∨ stop ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 7000 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  let level := Nat.clog 2 n
  let N := 2^level
  let base := freshBase n w level a u v nodes output
  let cursor := rawEnd n w a u v nodes output
  obtain ⟨tPrep,prepared,hPrepTrace,htPrep,hPrepCaches,hPrepared,hNodeInput,hN,hBound,hmPrep,hiPrep,hrPrep⟩ :=
    prepared_trace scheme n w a u v nodes output s h hRaw
  let rootReady := run rootArguments {prepared with pc:=0}
  obtain ⟨heRootArgs,hhRootArgs,hpRootArgs⟩ := program_correct rootArguments {prepared with pc:=0} rfl
  obtain ⟨hRoot,hRootCaches⟩ := root_values n N w level a u v nodes output prepared hPrepCaches
  have hmRootArgs : rootReady.memory=prepared.memory := run_memory rootArguments _
  have hReadyInput : NLAStructuredInverseDFSNodeModel.NodeInput N w base rootReady.memory := by
    rw [hmRootArgs]
    exact hNodeInput
  have hStack : cursor+3*level ≤ base := by dsimp [base,freshBase,cursor];omega
  obtain ⟨tRoot,inverted,heRoot,hhRoot,hpRoot,htRoot,hLeft,hRight,hmRoot,hiRoot,hrRoot⟩ :=
    NLAStructuredInverseDFSRoot.rootProgram_correct scheme hq w level base cursor hw {rootReady with pc:=0} rfl
      ⟨hRoot.dimension,hRoot.width,hRoot.base_eq,hRoot.cursor_eq⟩ hReadyInput hStack
  have hInvertedCaches : Caches n N w level a u v nodes output inverted :=
    Caches.transfer n N w level a u v nodes output hRootCaches (by intro i hi;exact hiRoot i (by omega))
  let cropReady := run cropArguments {inverted with pc:=0}
  obtain ⟨heCropArgs,hhCropArgs,hpCropArgs⟩ := program_correct cropArguments {inverted with pc:=0} rfl
  obtain ⟨⟨hCropRows,hCropCols,hCropStride,hCropSource,hCropOutput⟩,hCropCaches⟩ :=
    NLAStructuredInverseArbitraryArguments.crop_values n N w level a u v nodes output inverted hInvertedCaches
  have hOutEnd : output+2*n*n ≤ cursor := (rawEnd_covers n w a u v nodes output).2.2.2.2
  have hCropSeparate : output+2*n*n ≤ base := hOutEnd.trans (by dsimp [base,freshBase,cursor];omega)
  obtain ⟨tCrop,final,heCrop,hhCrop,hpCrop,htCrop,hWords,hmCrop,hInputCrop,hiCrop,hrCrop⟩ :=
    NLARectangularCropRoot.cropProgram_correct n N n base output {cropReady with pc:=0} rfl
      hCropRows hCropCols hCropStride hCropSource hCropOutput hN (Or.inr hCropSeparate)
  have hmCropArgs : cropReady.memory=inverted.memory := run_memory cropArguments _
  change readRect inverted.memory base N N*readRect rootReady.memory base N N=1 at hLeft
  rw [hmRootArgs,hPrepared.matrix] at hLeft
  have hInverseReady : readRect cropReady.memory base N N*
      NLAIdentityPaddingRefinement.paddedIdentity n N hN (readRect s.memory a n n)=1 := by
    rw [hmCropArgs]
    exact hLeft
  obtain ⟨hLeftFinal,hRightFinal⟩ := cropped_inverse n N base output a hN s.memory cropReady.memory final.memory hWords hInverseReady
  have hCropTail := ChainExecution.cons NLARectangularCropRows.cropProgram [] cropReady final final tCrop 0
    heCrop hhCrop (ChainExecution.nil final)
  have hCropArgsTail := ChainExecution.cons (program cropArguments) _ inverted cropReady final 5 _
    heCropArgs hhCropArgs hCropTail
  have hRootTail := ChainExecution.cons (NLAStructuredInverseDFSRootProgram.rootProgram scheme) _
    rootReady inverted final tRoot _ heRoot hhRoot hCropArgsTail
  have hArgsTail := ChainExecution.cons (program rootArguments) _ prepared rootReady final 4 _
    heRootArgs hhRootArgs hRootTail
  have hAll := NLAMatrixLinearForms.chainExecution_append hPrepTrace hArgsTail
  obtain ⟨rootStop,hRootStop,hmRootFrame⟩ := hmRoot
  let stop := NLAStructuredInversePaddingProgram.finish n N w v base+rootStop+base+cursor
  have hStopPrep : NLAStructuredInversePaddingProgram.finish n N w v base ≤ stop := by dsimp [stop];omega
  have hStopRoot : rootStop ≤ stop := by dsimp [stop];omega
  have hStopBase : base ≤ stop := by dsimp [stop];omega
  have hStopCursor : cursor ≤ stop := by dsimp [stop];omega
  have hCursorBase : cursor ≤ base := by dsimp [base,freshBase,cursor];omega
  change ∀ x, x<cursor ∨ NLAStructuredInversePaddingProgram.finish n N w v base ≤ x →
    prepared.memory x=s.memory x at hmPrep
  refine ⟨tPrep+tRoot+tCrop+13,final,?_,?_,hLeftFinal,hRightFinal,⟨stop,hStopCursor,?_⟩,?_,?_⟩
  · convert hAll using 1 <;> first | rfl | omega
  · change tPrep+tRoot+tCrop+13 ≤ 3*level+5+NLAStructuredInversePaddingProgram.clock n N w+
      NLAStructuredInverseDFSRootProgram.rootClock q R level w+n*(12*n+13)+9+48
    change tPrep ≤ 3*level+40+NLAStructuredInversePaddingProgram.clock n N w at htPrep
    omega
  · intro x hxOutput hxArena
    have hx : x<cursor ∨ stop ≤ x := hxArena
    have hOutRoot : x<base ∨ rootStop ≤ x := by omega
    have hOutStack : x<cursor ∨ cursor+3*level ≤ x := by
      have hBase : base=cursor+3*level := rfl
      omega
    have hOutPrep : x<cursor ∨ NLAStructuredInversePaddingProgram.finish n N w v base ≤ x := by omega
    exact (hmCrop x hxOutput).trans ((congrFun hmCropArgs x).trans
      ((hmRootFrame x hOutRoot hOutStack).trans ((congrFun hmRootArgs x).trans (hmPrep x hOutPrep))))
  · intro i hi
    calc final.indices i = cropReady.indices i := hiCrop i (by omega)
         _ = inverted.indices i := argument_frame cropArguments (by decide) inverted i (by omega)
         _ = rootReady.indices i := hiRoot i (by omega)
         _ = prepared.indices i := argument_frame rootArguments (by decide) prepared i (by omega)
         _ = s.indices i := hiPrep i hi
  · intro i hi
    calc final.registers i = cropReady.registers i := hrCrop i (by omega)
         _ = inverted.registers i := congrFun (run_reals cropArguments _) i
         _ = rootReady.registers i := hrRoot i hi
         _ = prepared.registers i := congrFun (run_reals rootArguments _) i
         _ = s.registers i := hrPrep i (by omega)

end NLAStructuredInverseArbitraryTrace
