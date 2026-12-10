module

/- Attributed source port of BatchedNodeEvaluationBatchBodyWork; original pinned source SHA256 d8698336b80fb1f3d14875d75bc70a47d976c43ca71ff4c7d212e03c8b3fb142. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeEvaluationBatchRowWork
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeInterpolationBodyWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedNodeEvaluationBatchBody
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialCoefficientArrayView
open NLAFFTClientBatchedNodeEvaluationBatchProgram NLAFFTClientBatchedNodeEvaluationBatchInvariant
open NLAFFTClientBatchedNodeEvaluationBatchControl NLAFFTClientBatchedNodeEvaluationBatchRow

theorem body_execute (K rows count points source nodes output arena row : ℕ) (hK : 32 ≤ K)
    (nodeValues : ℕ → ℂ) (initial s : MachineState) (hr : row<rows)
    (hSourceBefore : source+rows*(2*count) ≤ output) (hNodeBefore : nodes+2*points ≤ output)
    (hOutputBefore : output+rows*(2*points) ≤ arena)
    (hNodes : ∀ i<points,readComplex initial.memory nodes i=nodeValues i)
    (hp : s.pc=address K 2) (hInv : Invariant K rows count points source nodes output arena nodeValues initial row s) :
    ∃ ticks t,execute (batchProgram K) ticks s=some t ∧
      ticks ≤ NLAFFTClientBatchedNodeEvaluationExecution.rowClock K count points+11 ∧
      (batchProgram K)[t.pc]?=some (.indexAdd 35606 35606 35698 (address K 1)) ∧
      t.indices 35606=row ∧ t.indices 35600=rows ∧ t.indices 35698=1 ∧
      Invariant K rows count points source nodes output arena nodeValues initial (row+1)
        (countedLoopBump t 35606 35698 (address K 1)) := by
  have hOutArena : output ≤ arena:=by omega
  have hRowEnd:=output_row_before_arena rows points output arena row hr hOutputBefore
  have hPrefix:=input_prefix K rows count points source nodes output arena row nodeValues initial s hInv hOutArena
  have hNodeWords : ∀ i<points,readComplex s.memory nodes i=nodeValues i := by
    intro i hi
    exact (NLAFFTClientPolynomialArrayViewFrame.readComplex_prefix initial.memory s.memory nodes i output hPrefix
      (by omega)).trans (hNodes i hi)
  have hRaw : rowPolynomial s.memory source count row=rowPolynomial initial.memory source count row := by
    apply NLAFFTClientPolynomialArrayViewFrame.row_prefix initial.memory s.memory source rows count row output hPrefix
    · nlinarith only [hSourceBefore]
    · exact hr
  have hPoly : rowPolynomial s.memory (source+row*(2*count)) count 0=
      rowPolynomial initial.memory source count row :=
    (NLAFFTClientBatchedNodeInterpolationBody.row_polynomial_shift s.memory source count row).symm.trans hRaw
  obtain ⟨tc,copied,ec,pc,cc,cacheC,valuesC,mc,ic,rc⟩:=row_execute K rows count points source nodes output arena row hK hr
    nodeValues s hp hInv.cached hSourceBefore hNodeBefore hOutputBefore hNodeWords
  have hCompleted : ∀ j<row+1,∀ i<points,readComplex copied.memory output (j*points+i)=
      (rowPolynomial initial.memory source count j).eval (nodeValues i) := by
    intro j hj i hi
    by_cases hPrev : j<row
    · have hKeep : readComplex copied.memory output (j*points+i)=readComplex s.memory output (j*points+i) := by
        apply NLAFFTClientPolynomialArrayViewFrame.readComplex_prefix s.memory copied.memory output (j*points+i)
          (output+row*(2*points))
        · intro z hz
          exact mc z (Or.inl hz) (Or.inl (by omega))
        · have h:=Nat.mul_le_mul_right points (show j+1 ≤ row by omega)
          nlinarith only [hi,h]
      exact hKeep.trans (hInv.completed j hPrev i hi)
    · have heq : j=row:=by omega
      subst j
      have h:=valuesC i hi
      rw [hPoly] at h
      exact (NLAFFTClientBatchedRowReverseCopy.read_row_address copied.memory output points row i).symm.trans h
  obtain ⟨t,et,hAt,hCounter,hRows,hOne,hCached,hMemory,hReal,hIndex⟩:=
    advance_execute K rows count points source nodes output arena row copied pc cacheC
  have eAll : execute (batchProgram K) (tc+3) s=some t := by
    rw [execute_add,ec,Option.bind_some]
    exact et
  refine ⟨tc+3,t,eAll,by omega,hAt,hCounter,hRows,hOne,hCached,?_,?_,?_,?_⟩
  · change ∀ j<row+1,∀ i<points,readComplex t.memory output (j*points+i)=
      (rowPolynomial initial.memory source count j).eval (nodeValues i)
    rw [hMemory]
    exact hCompleted
  · intro z hz hs
    change t.memory z=initial.memory z
    rw [hMemory]
    have hNext : output+(row+1)*(2*points)=output+row*(2*points)+2*points:=by ring
    have hOutside : z<output+row*(2*points) ∨ output+row*(2*points)+2*points ≤ z := by
      rcases hz with hz|hz
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hOld : z<output ∨ output+row*(2*points) ≤ z := by
      rcases hz with hz|hz
      · exact Or.inl hz
      · exact Or.inr (by omega)
    exact (mc z hOutside hs).trans (hInv.memoryFrame z hOld hs)
  · intro i hi
    change (Function.update t.indices 35606 (t.indices 35606+t.indices 35698)) i=initial.indices i
    rw [Function.update_of_ne (by omega : i≠35606)]
    exact (hIndex i hi).trans ((ic i hi).trans (hInv.indexFrame i hi))
  · intro i hi
    change t.registers i=initial.registers i
    exact (congrFun hReal i).trans ((rc i hi).trans (hInv.realFrame i hi))

end NLAFFTClientBatchedNodeEvaluationBatchBody
