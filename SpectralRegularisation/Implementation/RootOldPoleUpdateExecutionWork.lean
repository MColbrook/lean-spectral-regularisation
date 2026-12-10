module

public import SpectralRegularisation.Implementation.RootOldPoleUpdateCodeWork
public import SpectralRegularisation.Implementation.RootOldPoleArrayMeaningWork
public import SpectralRegularisation.Implementation.ComplexArrayCopyWork
public import SpectralRegularisation.Implementation.RealWeightedBlockAxpyWork
public import SpectralRegularisation.Implementation.RootSeedTriangularViewsWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Actual fresh Bnew=Bold+K*P. Both ordinary kernels, every ABI setter,
the scalar copy and all six compiler transfers are executed internally.
No matrix value, successful trace or cost is supplied by the caller. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleUpdateExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLARootOldPoleUpdateCode NLARootOldPoleArrayMeaning
open scoped Matrix.Norms.L2Operator

def sources : List Program := [program setupAssignments,NLAComplexArrayCopy.copyProgram,
  program bridgeAssignments,scalarProgram,NLARealWeightedBlockAxpy.blockAxpyProgram,program finishAssignments]

def size : ℕ := (sources.map List.length).sum

def updateProgram : Program := chainCode sources 0 size++[.halt]

structure Result (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  bits : final.indices 4500=initial.indices 4500
  output_pointer : final.indices 106400=initial.indices 31
  end_pointer : final.indices 106401=endPointer (initial.indices 0) (initial.indices 31)
  frontier : final.indices 31=final.indices 106401
  matrix : readMatrix final.memory (final.indices 106400) (initial.indices 0)=
    readMatrix initial.memory (initial.indices 91086) (initial.indices 0)+
      (initial.registers 106165:ℂ) • readMatrix initial.memory (initial.indices 106200) (initial.indices 0)
  memory : ∀ a,a < initial.indices 31 ∨ final.indices 31 ≤ a → final.memory a=initial.memory a
  indices : ∀ i,33504 ≤ i → (i < 106400 ∨ 106500 ≤ i) → final.indices i=initial.indices i
  reals : ∀ r,9 ≤ r → final.registers r=initial.registers r

theorem result_pc_transfer {initial final : MachineState} (h : Result initial final) (pc : ℕ) :
    Result initial {final with pc:=pc} := by exact {h with}

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted updateProgram s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,updateProgram,hp,size] using h

theorem updateProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hB : initial.indices 91086+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hP : initial.indices 106200+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    ∃ ticks final,execute updateProgram ticks initial=some final ∧ Halted updateProgram final ∧
      ticks ≤ 100*(initial.indices 0+1)^2 ∧ Result initial final := by
  let n:=initial.indices 0
  let old:=initial.indices 91086
  let product:=initial.indices 106200
  let output:=initial.indices 31
  let loaded:=run setupAssignments initial
  have hValues:=setup_values initial
  have hSetupFrame:=setup_frame initial
  obtain ⟨heSetup,hhSetup,_⟩:=program_correct setupAssignments initial hp
  obtain ⟨tc,copied,heCopy,hhCopy,_,htc,_,_,_,hCopyWords,hCopyMemory,hCopyIndices,hCopyReals⟩:=
    NLAComplexArrayCopy.copyProgram_correct (n*n) old output (Or.inr hB)
      {loaded with pc:=0} rfl hValues.2.2.2.2.1 hValues.2.2.2.2.2.1 hValues.2.2.2.2.2.2
  have hCopyCache : ∀ i,106400 ≤ i → i < 106500 → copied.indices i=loaded.indices i := by
    intro i hLow hHigh
    apply hCopyIndices i (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have hZero : copied.indices 106490=0 :=
    (hCopyCache 106490 (by decide) (by decide)).trans hValues.2.2.2.1
  have hN : copied.indices 106410=n :=
    (hCopyCache 106410 (by decide) (by decide)).trans hValues.1
  have hOutput : copied.indices 106400=output :=
    (hCopyCache 106400 (by decide) (by decide)).trans hValues.2.1
  have hEnd : copied.indices 106401=endPointer n output :=
    (hCopyCache 106401 (by decide) (by decide)).trans hValues.2.2.1
  have hProduct : copied.indices 106200=product :=
    (hCopyIndices 106200 (by decide) (by decide)).trans
      (hSetupFrame.2.2 106200 (by decide) (Or.inl (by decide)))
  let bridged:=run bridgeAssignments {copied with pc:=0}
  have hBridgeValues:=bridge_values {copied with pc:=0} hZero
  have hBridgeFrame:=bridge_frame {copied with pc:=0}
  obtain ⟨heBridge,hhBridge,_⟩:=program_correct bridgeAssignments {copied with pc:=0} rfl
  let scalar:=scalarState {bridged with pc:=0}
  have hScalarFrame:=scalar_frame {bridged with pc:=0}
  obtain ⟨heScalar,hhScalar,hAlphaRaw⟩:=scalar_correct {bridged with pc:=0} rfl
  have hAlpha : scalar.registers 8=initial.registers 106165 :=
    hAlphaRaw.trans ((congrFun hBridgeFrame.2.1 106165).trans
      ((hCopyReals 106165 (by decide)).trans (congrFun hSetupFrame.2.1 106165)))
  have hM : scalar.indices 0=n := hBridgeValues.1.trans hN
  have hStride : scalar.indices 20=n := hBridgeValues.2.1.trans hN
  have hSource : scalar.indices 16=product := hBridgeValues.2.2.1.trans hProduct
  have hTarget : scalar.indices 17=output := hBridgeValues.2.2.2.trans hOutput
  have hSeparate : product+2*n*n ≤ output ∨ output+2*n*n ≤ product := by
    apply Or.inl
    simpa only [n,product,output,Nat.mul_assoc] using hP
  obtain ⟨ta,middle,heAxpy,hhAxpy,_,hta,hAxpyWords,hAxpyMemory,_,_,_,_,hAxpyIndices,hAxpyReals⟩:=
    NLARealWeightedBlockAxpy.blockAxpyProgram_correct n n product output {scalar with pc:=0}
      (le_refl n) hSeparate rfl hM hStride hSource hTarget
  have hCoreIndices : ∀ i,21 ≤ i → i ∉ [33500,33501,33502,33503] →
      (i < 106400 ∨ 106500 ≤ i) → middle.indices i=initial.indices i := by
    intro i hLow hNot hPrivate
    exact (hAxpyIndices i (by omega)).trans
      ((hBridgeFrame.2.2 i (by omega) (by omega) (by omega) (by omega)).trans
        ((hCopyIndices i (by omega) hNot).trans (hSetupFrame.2.2 i (by omega) hPrivate)))
  have hMiddleCache : ∀ i,106400 ≤ i → i < 106500 → middle.indices i=loaded.indices i := by
    intro i hLow hHigh
    exact (hAxpyIndices i (by omega)).trans
      ((hBridgeFrame.2.2 i (by omega) (by omega) (by omega) (by omega)).trans (hCopyCache i hLow hHigh))
  have hMiddleReals : ∀ r,9 ≤ r → middle.registers r=initial.registers r := by
    intro r hLow
    exact (hAxpyReals r (by omega)).trans
      ((hScalarFrame.2.2 r (by omega)).trans ((congrFun hBridgeFrame.2.1 r).trans
        ((hCopyReals r hLow).trans (congrFun hSetupFrame.2.1 r))))
  have hInputMemory : scalar.memory=copied.memory := hScalarFrame.1.trans hBridgeFrame.1
  have hCopiedMatrix : readMatrix copied.memory output n=readMatrix initial.memory old n := by
    apply copy_matrix n old output initial.memory copied.memory
    intro j hj
    simpa only [loaded,run_memory] using hCopyWords j hj
  have hProductMatrix : readMatrix copied.memory product n=readMatrix initial.memory product n := by
    apply NLARootSeedTriangularViews.readMatrix_prefix_eq n product output
    · exact hP
    · intro address ha
      exact (hCopyMemory address (Or.inl ha)).trans (congrFun hSetupFrame.1 address)
  have hMatrix : readMatrix middle.memory output n=readMatrix initial.memory old n+
      (initial.registers 106165:ℂ) • readMatrix initial.memory product n := by
    have h:=axpy_matrix n product output scalar.memory middle.memory (scalar.registers 8) hAxpyWords
    rw [hInputMemory,hCopiedMatrix,hProductMatrix,hAlpha] at h
    exact h
  have hMiddleZero : middle.indices 106490=0 :=
    (hMiddleCache 106490 (by decide) (by decide)).trans hValues.2.2.2.1
  let done:=run finishAssignments {middle with pc:=0}
  have hDoneValues:=finish_values {middle with pc:=0} hMiddleZero
  have hDoneFrame:=finish_frame {middle with pc:=0}
  obtain ⟨heFinish,hhFinish,_⟩:=program_correct finishAssignments {middle with pc:=0} rfl
  have hDoneOutput : done.indices 106400=output :=
    (hDoneFrame.2.2 106400 (by decide) (by decide)).trans
      ((hMiddleCache 106400 (by decide) (by decide)).trans hValues.2.1)
  have hDoneEnd : done.indices 106401=endPointer n output :=
    (hDoneFrame.2.2 106401 (by decide) (by decide)).trans
      ((hMiddleCache 106401 (by decide) (by decide)).trans hValues.2.2.1)
  have hDoneFront : done.indices 31=endPointer n output :=
    hDoneValues.2.trans ((hMiddleCache 106401 (by decide) (by decide)).trans hValues.2.2.1)
  have hResult : Result initial done := by
    refine {
      dimension:=hDoneValues.1.trans ((hMiddleCache 106410 (by decide) (by decide)).trans hValues.1)
      bits:=?_
      output_pointer:=hDoneOutput
      end_pointer:=hDoneEnd
      frontier:=hDoneFront.trans hDoneEnd.symm
      matrix:=?_
      memory:=?_
      indices:=?_
      reals:=?_ }
    · exact (hDoneFrame.2.2 4500 (by decide) (by decide)).trans
        (hCoreIndices 4500 (by decide) (by decide) (Or.inl (by decide)))
    · rw [hDoneOutput,hDoneFrame.1]
      exact hMatrix
    · intro address hAddress
      rw [hDoneFrame.1]
      have hOutside : address < output ∨ output+2*(n*n) ≤ address := by
        change address < output ∨ done.indices 31 ≤ address at hAddress
        rw [hDoneFront] at hAddress
        exact hAddress
      exact (hAxpyMemory address (square_outside_rows n output address hOutside)).trans
        ((congrFun hInputMemory address).trans
          ((hCopyMemory address hOutside).trans (congrFun hSetupFrame.1 address)))
    · intro i hLow hPrivate
      have hNot : i ∉ [33500,33501,33502,33503] := by
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        omega
      exact (hDoneFrame.2.2 i (by omega) (by omega)).trans (hCoreIndices i (by omega) hNot hPrivate)
    · intro r hLow
      exact (congrFun hDoneFrame.2.1 r).trans (hMiddleReals r hLow)
  have hReset : {initial with pc:=0}=initial := by cases initial; simp_all
  have hFirst : execute (program setupAssignments) 9 {initial with pc:=0}=some loaded := by
    rw [hReset]
    exact heSetup
  have h6 : ChainExecution [program finishAssignments] middle (2+1+0) done :=
    .cons _ [] middle done done 2 0 heFinish hhFinish (.nil done)
  have h5 : ChainExecution [NLARealWeightedBlockAxpy.blockAxpyProgram,program finishAssignments]
      scalar (ta+1+(2+1+0)) done := .cons _ _ scalar middle done ta _ heAxpy hhAxpy h6
  have h4 : ChainExecution [scalarProgram,NLARealWeightedBlockAxpy.blockAxpyProgram,program finishAssignments]
      bridged (1+1+(ta+1+(2+1+0))) done := .cons _ _ bridged scalar done 1 _ heScalar hhScalar h5
  have h3 : ChainExecution [program bridgeAssignments,scalarProgram,
      NLARealWeightedBlockAxpy.blockAxpyProgram,program finishAssignments]
      copied (4+1+(1+1+(ta+1+(2+1+0)))) done := .cons _ _ copied bridged done 4 _ heBridge hhBridge h4
  have h2 : ChainExecution [NLAComplexArrayCopy.copyProgram,program bridgeAssignments,scalarProgram,
      NLARealWeightedBlockAxpy.blockAxpyProgram,program finishAssignments]
      loaded (tc+1+(4+1+(1+1+(ta+1+(2+1+0))))) done := .cons _ _ loaded copied done tc _ heCopy hhCopy h3
  have hTrace : ChainExecution sources initial (9+1+(tc+1+(4+1+(1+1+(ta+1+(2+1+0)))))) done :=
    .cons _ _ initial loaded done 9 _ hFirst hhSetup h2
  have hExec:=NLARootChargedChainEndpoint.chain_executes sources size (by simp [sources])
    initial done (9+1+(tc+1+(4+1+(1+1+(ta+1+(2+1+0)))))) hp hTrace
  refine ⟨9+1+(tc+1+(4+1+(1+1+(ta+1+(2+1+0))))),{done with pc:=size},hExec,
    program_halted _ rfl,?_,result_pc_transfer hResult size⟩
  nlinarith only [htc,hta]

end NLARootOldPoleUpdateExecution
end
