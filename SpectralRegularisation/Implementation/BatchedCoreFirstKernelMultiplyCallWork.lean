module

/- Source-faithful proof adaptation from BatchedCoreTwoProductMultiplyCallWork.lean for the new CLOSED first-product program. Imported mathematical and existing Core65 proofs receive zero repeated paper credit. -/
public import SpectralRegularisation.Implementation.BatchedCoreFirstKernelWindowCallWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreFirstKernelMultiplyCall
open NLABatchedCoreFirstKernelCode
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedCoreTwoProductProgram NLABatchedCoreTwoProductData
open NLABatchedCoreTwoProductBuffers NLABatchedCoreFirstKernelCode
open NLABatchedCoreTwoProductArguments NLABatchedCoreFirstKernelWindowCall
variable {q R : ℕ}

theorem product_inputs_transfer (V : NLAPolynomialTallSkinnyData.Layout) (s t : MachineState)
    (h : NLAPolynomialTallSkinnyData.Inputs V s) (hi : t.indices=s.indices) :
    NLAPolynomialTallSkinnyData.Inputs V t := by
  constructor
  · exact (congrFun hi 0).trans h.order_eq
  · exact (congrFun hi 1).trans h.rows_eq
  · exact (congrFun hi 2).trans h.inner_eq
  · exact (congrFun hi 3).trans h.cols_eq
  · exact (congrFun hi 4).trans h.count_eq
  · exact (congrFun hi 5).trans h.keep_eq
  · exact (congrFun hi 15).trans h.left_eq
  · exact (congrFun hi 16).trans h.right_eq
  · exact (congrFun hi 17).trans h.output_eq
  · exact (congrFun hi 18).trans h.arena_eq

theorem multiply_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 2 ≤ K) (hq : 2 ≤ q) (L : Layout) (V : NLAPolynomialTallSkinnyData.Layout)
    (args : List Assignment) (b kernel next : ℕ) (hb : b<15) (hk : kernel<15)
    (hArgsBlock : block K scheme b=call K scheme b kernel (program args))
    (hKernelBlock : block K scheme kernel=call K scheme kernel next (NLAPolynomialTallSkinnyProgram.tallSkinnyProgram K scheme))
    (hLow : ∀ a∈args, destination a<18000)
    (hInput : ∀ u, Ready L u → NLAPolynomialTallSkinnyData.Inputs V (run args u))
    (hw : 0<V.order) (hCols : V.cols ≤ V.order) (hKeep : V.keep ≤ 2*V.inputCount+1)
    (hLeft : V.left+2*(V.rows*NLAPolynomialTallSkinnyData.leftStride V+V.inner*V.inputCount+V.inputCount) ≤ V.arena)
    (hRight : V.right+2*(V.inner*NLAPolynomialTallSkinnyData.rightStride V+V.cols*V.inputCount+V.inputCount) ≤ V.arena)
    (hBefore : V.output+2*(V.rows*(V.cols*V.keep)+V.cols*V.keep+V.keep) ≤ V.arena)
    (hLeftInput : V.left+2*((V.rows*V.inner)*V.inputCount) ≤ V.output)
    (hRightInput : V.right+2*((V.inner*V.cols)*V.inputCount) ≤ V.output)
    (s : MachineState) (hpc : s.pc=address K scheme b) (h : Ready L s) :
    ∃ ticks t, execute (firstKernelProgram K scheme) ticks s=some t ∧ t.pc=address K scheme next ∧
      Ready L t ∧ ticks ≤ args.length+NLAPolynomialTallSkinnyExecution.gridClock K q R V+2 ∧
      NLAPolynomialTallSkinnyCorrectness.Updated V s.memory t.memory ∧
      (∀ z, (z<V.output ∨ NLAPolynomialTallSkinnyData.outputEnd V ≤ z) →
        (z<V.arena ∨ NLAPolynomialTallSkinnyInnerLoop.arenaEnd K q R V ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 18200 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ready,ha,hpa,hra,hma,hrra,hia,hha⟩:=arguments_execute K scheme L args b kernel hb hArgsBlock hLow s hpc h
  have h0 : Ready L {s with pc:=0} := ready_transfer L s _ h (fun _ _ => rfl)
  have haInput:=product_inputs_transfer V _ ready (hInput _ h0) hia
  have haInput0:=product_inputs_transfer V ready {ready with pc:=0} haInput rfl
  obtain ⟨tk,u,he,hh,_,ht,hu,_,_,_,_,_,hm,hi,hr⟩:=
    NLAPolynomialTallSkinnyCorrectness.tallSkinnyProgram_correct K scheme hK hq V {ready with pc:=0}
      rfl haInput0 hw hCols hKeep hLeft hRight hBefore hLeftInput hRightInput
  have hCall:=execute_call K scheme kernel next (NLAPolynomialTallSkinnyProgram.tallSkinnyProgram K scheme)
    hk hKernelBlock ready u hpa tk he hh
  have hExec : execute (firstKernelProgram K scheme) (args.length+1+(tk+1)) s=
      some (callResult K scheme kernel next u) := by
    rw [execute_add,ha,Option.bind_some]
    exact hCall
  refine ⟨args.length+1+(tk+1),callResult K scheme kernel next u,hExec,rfl,?_,by omega,?_,?_,?_,?_⟩
  · apply ready_transfer L ready _ hra
    intro i hi'
    exact hi i (by omega)
  · change NLAPolynomialTallSkinnyCorrectness.Updated V s.memory u.memory
    rw [←hma]
    exact hu
  · intro z hz ha'
    exact (hm z hz ha').trans (congrFun hma z)
  · intro i hi'
    exact (hi i (by omega)).trans (hha i hi')
  · intro i hi'
    exact (hr i hi').trans (congrFun hrra i)

end NLABatchedCoreFirstKernelMultiplyCall
