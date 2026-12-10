module

/- Attributed source port of BatchedCoreRhsBatchCallsWork; original pinned source SHA256 22828a1fdff905d0e8012d1da0bbd378127a3949ed84b71d2e866f055ff1598c. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreRhsBatchPreparationWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductMultiplyCallWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductJoinCallWork

@[expose] public section

/-! Relocation/caller architecture reused from the author's checked Core65.
Each of the three kernels below is actually executed in the new batch code. -/
noncomputable section
namespace NLAFFTClientBatchedCoreRhsBatchCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreRhsBatchData
open NLAFFTClientBatchedCoreRhsBatchProgram NLAFFTClientBatchedCoreRhsBatchCode
open NLAFFTClientBatchedCoreRhsBatchCache NLAFFTClientBatchedCoreRhsBatchPreparation
open NLAFFTClientBatchedCoreTwoProductWindowCall
open NLAFFTClientBatchedCoreTwoProductMultiplyCall NLAFFTClientBatchedCoreTwoProductJoinCall
variable {q R : ℕ}

theorem arguments_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (start : ℕ) (args : List Assignment) (b next : ℕ) (hb : b<13)
    (hBlock : NLAFFTClientBatchedCoreRhsBatchProgram.block K scheme b=
      NLAFFTClientBatchedCoreRhsBatchProgram.call K scheme b next (program args))
    (hLow : ∀ a∈args, destination a<18000)
    (s : MachineState) (hpc : s.pc=NLAFFTClientBatchedCoreRhsBatchProgram.address K scheme b)
    (h : BatchReady L start s) :
    ∃ t, execute (rhsBatchProgram K scheme) (args.length+1) s=some t ∧
      t.pc=NLAFFTClientBatchedCoreRhsBatchProgram.address K scheme next ∧ BatchReady L start t ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      t.indices=(run args {s with pc:=0}).indices ∧
      (∀ i, 22100 ≤ i → t.indices i=s.indices i) := by
  obtain ⟨t,he,hp,_,hm,hr,hi,hh⟩:=NLAFFTClientBatchedCoreRhsBatchPreparation.assignments_execute
    K scheme L args b next hb hBlock (fun a ha => Or.inl (hLow a ha))
      (fun a ha => lt_trans (hLow a ha) (by decide)) s hpc h.cached
  have h0 : BatchReady L start {s with pc:=0} := batch_transfer L start s _ h (fun _ _ => rfl)
  have hu:=batch_run L start args {s with pc:=0} h0 hLow
  exact ⟨t,he,hp,batch_transfer L start _ t hu (fun i _ => congrFun hi i),hm,hr,hi,hh⟩

theorem window_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (start : ℕ) (V : NLABatchedPolynomialWindowData.Layout)
    (args : List Assignment) (b kernel next : ℕ) (hb : b<13) (hk : kernel<13)
    (hArgsBlock : NLAFFTClientBatchedCoreRhsBatchProgram.block K scheme b=
      NLAFFTClientBatchedCoreRhsBatchProgram.call K scheme b kernel (program args))
    (hKernelBlock : NLAFFTClientBatchedCoreRhsBatchProgram.block K scheme kernel=
      NLAFFTClientBatchedCoreRhsBatchProgram.call K scheme kernel next NLABatchedPolynomialWindowProgram.panelProgram)
    (hLow : ∀ a∈args, destination a<18000)
    (hInput : ∀ u, BatchReady L start u → NLABatchedPolynomialWindowData.Inputs V (run args u))
    (hBefore : V.source+2*(V.sourceRows*V.rowStride+V.sourceCols*V.colStride+V.sourceCount) ≤ V.output)
    (hShift : V.shift+V.sourceCount ≤ V.outCount)
    (s : MachineState) (hpc : s.pc=NLAFFTClientBatchedCoreRhsBatchProgram.address K scheme b)
    (h : BatchReady L start s) :
    ∃ ticks t, execute (rhsBatchProgram K scheme) ticks s=some t ∧
      t.pc=NLAFFTClientBatchedCoreRhsBatchProgram.address K scheme next ∧ BatchReady L start t ∧
      ticks ≤ args.length+windowClock V+2 ∧
      NLABatchedPolynomialWindowData.Completed V t.memory s.memory (V.outRows*V.outCols) ∧
      (∀ z, z<V.output ∨ V.output+2*V.outCount*(V.outRows*V.outCols) ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 22100 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ready,ha,hpa,hra,hma,hrra,hia,hha⟩:=arguments_execute K scheme L start args b kernel hb hArgsBlock hLow s hpc h
  have h0 : BatchReady L start {s with pc:=0} := batch_transfer L start s _ h (fun _ _ => rfl)
  have haInput:=window_inputs_transfer V _ ready (hInput _ h0) hia
  have haInput0:=window_inputs_transfer V ready {ready with pc:=0} haInput rfl
  obtain ⟨tk,u,he,hh,_,ht,hw,_,_,_,_,_,hm,hi,hr⟩:=
    NLABatchedPolynomialWindowExecution.panelProgram_correct V {ready with pc:=0} rfl haInput0 hBefore hShift
  have hCall:=NLAFFTClientBatchedCoreRhsBatchCode.execute_call K scheme kernel next _ hk hKernelBlock ready u hpa tk he hh
  have hExec : execute (rhsBatchProgram K scheme) (args.length+1+(tk+1)) s=
      some (NLAFFTClientBatchedCoreRhsBatchCode.callResult K scheme kernel next u) := by
    rw [execute_add,ha,Option.bind_some]
    exact hCall
  refine ⟨_,_,hExec,rfl,?_,?_,?_,?_,?_,?_⟩
  · apply batch_transfer L start ready _ hra
    intro i hi'
    exact hi i (by omega)
  · dsimp only [windowClock]
    omega
  · change NLABatchedPolynomialWindowData.Completed V u.memory s.memory _
    rw [←hma]
    exact hw
  · intro z hz
    exact (hm z hz).trans (congrFun hma z)
  · intro i hi'
    exact (hi i (by omega)).trans (hha i hi')
  · intro i hi'
    exact (hr i hi').trans (congrFun hrra i)

theorem multiply_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (start : ℕ) (V : NLAFFTClientPolynomialTallSkinnyData.Layout)
    (args : List Assignment) (b kernel next : ℕ) (hb : b<13) (hk : kernel<13)
    (hArgsBlock : NLAFFTClientBatchedCoreRhsBatchProgram.block K scheme b=
      NLAFFTClientBatchedCoreRhsBatchProgram.call K scheme b kernel (program args))
    (hKernelBlock : NLAFFTClientBatchedCoreRhsBatchProgram.block K scheme kernel=
      NLAFFTClientBatchedCoreRhsBatchProgram.call K scheme kernel next (NLAFFTClientPolynomialTallSkinnyProgram.tallSkinnyProgram K scheme))
    (hLow : ∀ a∈args, destination a<18000)
    (hInput : ∀ u, BatchReady L start u → NLAFFTClientPolynomialTallSkinnyData.Inputs V (run args u))
    (hw : 0<V.order) (hCols : V.cols ≤ V.order) (hKeep : V.keep ≤ 2*V.inputCount+1)
    (hLeft : V.left+2*(V.rows*NLAFFTClientPolynomialTallSkinnyData.leftStride V+V.inner*V.inputCount+V.inputCount) ≤ V.arena)
    (hRight : V.right+2*(V.inner*NLAFFTClientPolynomialTallSkinnyData.rightStride V+V.cols*V.inputCount+V.inputCount) ≤ V.arena)
    (hBefore : V.output+2*(V.rows*(V.cols*V.keep)+V.cols*V.keep+V.keep) ≤ V.arena)
    (hLeftInput : V.left+2*((V.rows*V.inner)*V.inputCount) ≤ V.output)
    (hRightInput : V.right+2*((V.inner*V.cols)*V.inputCount) ≤ V.output)
    (s : MachineState) (hpc : s.pc=NLAFFTClientBatchedCoreRhsBatchProgram.address K scheme b)
    (h : BatchReady L start s) :
    ∃ ticks t, execute (rhsBatchProgram K scheme) ticks s=some t ∧
      t.pc=NLAFFTClientBatchedCoreRhsBatchProgram.address K scheme next ∧ BatchReady L start t ∧
      ticks ≤ args.length+NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R V+2 ∧
      NLAFFTClientPolynomialTallSkinnyCorrectness.Updated V s.memory t.memory ∧
      (∀ z, (z<V.output ∨ NLAFFTClientPolynomialTallSkinnyData.outputEnd V ≤ z) →
        (z<V.arena ∨ NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R V ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 22100 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ready,ha,hpa,hra,hma,hrra,hia,hha⟩:=arguments_execute K scheme L start args b kernel hb hArgsBlock hLow s hpc h
  have h0 : BatchReady L start {s with pc:=0} := batch_transfer L start s _ h (fun _ _ => rfl)
  have haInput:=product_inputs_transfer V _ ready (hInput _ h0) hia
  have haInput0:=product_inputs_transfer V ready {ready with pc:=0} haInput rfl
  obtain ⟨tk,u,he,hh,_,ht,hu,_,_,_,_,_,hm,hi,hr⟩:=
    NLAFFTClientPolynomialTallSkinnyCorrectness.tallSkinnyProgram_correct K scheme hK hq V {ready with pc:=0}
      rfl haInput0 hw hCols hKeep hLeft hRight hBefore hLeftInput hRightInput
  have hCall:=NLAFFTClientBatchedCoreRhsBatchCode.execute_call K scheme kernel next _ hk hKernelBlock ready u hpa tk he hh
  have hExec : execute (rhsBatchProgram K scheme) (args.length+1+(tk+1)) s=
      some (NLAFFTClientBatchedCoreRhsBatchCode.callResult K scheme kernel next u) := by
    rw [execute_add,ha,Option.bind_some]
    exact hCall
  refine ⟨_,_,hExec,rfl,?_,by omega,?_,?_,?_,?_⟩
  · apply batch_transfer L start ready _ hra
    intro i hi'
    exact hi i (by omega)
  · change NLAFFTClientPolynomialTallSkinnyCorrectness.Updated V s.memory u.memory
    rw [←hma]
    exact hu
  · intro z hz ha'
    exact (hm z hz ha').trans (congrFun hma z)
  · intro i hi'
    exact (hi i (by omega)).trans (hha i hi')
  · intro i hi'
    exact (hr i hi').trans (congrFun hrra i)

theorem join_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (start : ℕ) (s : MachineState)
    (hpc : s.pc=NLAFFTClientBatchedCoreRhsBatchProgram.address K scheme 9) (h : BatchReady L start s)
    (hBefore : bufferEnd L ≤ L.output) :
    ∃ ticks t, execute (rhsBatchProgram K scheme) ticks s=some t ∧
      t.pc=NLAFFTClientBatchedCoreRhsBatchProgram.address K scheme 11 ∧ BatchReady L start t ∧
      ticks ≤ NLABatchedPolynomialJoinExecution.joinClock
        (NLAFFTClientBatchedCoreRhsBatchData.joinLayout L start (batchCount L start))+10 ∧
      NLAFFTClientBatchedPolynomialJoinCorrectness.Updated
        (NLAFFTClientBatchedCoreRhsBatchData.joinLayout L start (batchCount L start)) s.memory t.memory ∧
      (∀ z, z<(NLAFFTClientBatchedCoreRhsBatchData.joinLayout L start (batchCount L start)).output ∨
        NLABatchedPolynomialJoinData.outputEnd (NLAFFTClientBatchedCoreRhsBatchData.joinLayout L start (batchCount L start)) ≤ z →
          t.memory z=s.memory z) ∧
      (∀ i, 22100 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let V:=NLAFFTClientBatchedCoreRhsBatchData.joinLayout L start (batchCount L start)
  have hLow : ∀ a∈NLAFFTClientBatchedCoreRhsBatchProgram.joinAssignments, destination a<18000 := by
    simp [NLAFFTClientBatchedCoreRhsBatchProgram.joinAssignments,destination]
  obtain ⟨ready,ha,hpa,hra,hma,hrra,hia,hha⟩:=arguments_execute K scheme L start
    NLAFFTClientBatchedCoreRhsBatchProgram.joinAssignments 9 10 (by decide) rfl hLow s hpc h
  have h0 : BatchReady L start {s with pc:=0} := batch_transfer L start s _ h (fun _ _ => rfl)
  have haInput:=join_inputs_transfer V _ ready (NLAFFTClientBatchedCoreRhsBatchCache.join_inputs L start _ h0) hia
  have haInput0:=join_inputs_transfer V ready {ready with pc:=0} haInput rfl
  have hb : batchCount L start ≤ L.beta := (count_bounds L start).2.trans (Nat.sub_le _ _)
  obtain ⟨tk,u,he,hh,_,ht,hu,_,_,_,_,hm,hi,hr⟩:=
    NLAFFTClientBatchedPolynomialJoinCorrectness.joinProgram_correct V {ready with pc:=0}
      rfl haInput0 (join_before L start (batchCount L start) hb hBefore)
  have hCall:=NLAFFTClientBatchedCoreRhsBatchCode.execute_call K scheme 10 11 _ (by decide) rfl ready u hpa tk he hh
  have hExec : execute (rhsBatchProgram K scheme) (9+(tk+1)) s=
      some (NLAFFTClientBatchedCoreRhsBatchCode.callResult K scheme 10 11 u) := by
    rw [execute_add,show 9=NLAFFTClientBatchedCoreRhsBatchProgram.joinAssignments.length+1 by rfl,ha,Option.bind_some]
    exact hCall
  refine ⟨_,_,hExec,rfl,?_,by dsimp only [V] at ht;omega,?_,?_,?_,?_⟩
  · apply batch_transfer L start ready _ hra
    intro i hi'
    exact hi i (by omega)
  · change NLAFFTClientBatchedPolynomialJoinCorrectness.Updated V s.memory u.memory
    rw [←hma]
    exact hu
  · intro z hz
    exact (hm z hz).trans (congrFun hma z)
  · intro i hi'
    exact (hi i (by omega)).trans (hha i hi')
  · intro i hi'
    exact (hr i hi').trans (congrFun hrra i)

end NLAFFTClientBatchedCoreRhsBatchCalls
