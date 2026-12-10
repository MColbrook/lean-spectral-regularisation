module

/- Attributed source port of BatchedNodeEvaluationBatchRowWork; original pinned source SHA256 d4130cb79c995e0d0e6224db6afb8a0270bcba2bbd8937cd586266eafe465698. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeEvaluationBatchControlWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedNodeEvaluationBatchRow
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedNodeEvaluationBatchProgram NLAFFTClientBatchedNodeEvaluationBatchInvariant NLAFFTClientBatchedNodeEvaluationBatchControl
open NLAFFTClientPolynomialCoefficientArrayView

theorem row_execute (K rows count points source nodes output arena row : ℕ) (hK : 32 ≤ K) (hr : row<rows)
    (nodeValues : ℕ → ℂ) (s : MachineState) (hp : s.pc=address K 2)
    (hc : Cached rows count points source nodes output arena row s)
    (hSourceBefore : source+rows*(2*count) ≤ output) (hNodeBefore : nodes+2*points ≤ output)
    (hOutputBefore : output+rows*(2*points) ≤ arena)
    (hNodes : ∀ i<points,NLAPolynomialDegree.readComplex s.memory nodes i=nodeValues i) :
    ∃ ticks t,execute (batchProgram K) ticks s=some t ∧ t.pc=address K 4 ∧
      ticks ≤ NLAFFTClientBatchedNodeEvaluationExecution.rowClock K count points+8 ∧
      Cached rows count points source nodes output arena row t ∧
      (∀ i<points,NLAPolynomialDegree.readComplex t.memory (output+row*(2*points)) i=
        (rowPolynomial s.memory (source+row*(2*count)) count 0).eval (nodeValues i)) ∧
      (∀ z,(z<output+row*(2*points) ∨ output+row*(2*points)+2*points ≤ z) →
        (z<arena ∨ NLAFFTClientBatchedNodeEvaluationExecution.scratchEnd K count points arena ≤ z) → t.memory z=s.memory z) ∧
      (∀ i,35800 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  let a:=run rowAssignments initial
  let ready:=callResult K 2 3 a
  obtain ⟨ea,ha,_⟩:=program_correct rowAssignments initial rfl
  have eSetup:=execute_call K 2 3 (program rowAssignments) (by decide) rfl s a hp rowAssignments.length ea ha
  obtain ⟨a0,a1,a15,a16,a17,a18⟩:=row_ready rows count points source nodes output arena row s hc
  have hSourceEnd:=source_row_before_output rows count source output row hr hSourceBefore
  have hOutEnd:=output_row_before_arena rows points output arena row hr hOutputBefore
  have hi0 : Cached rows count points source nodes output arena row initial:=
    cached_transfer rows count points source nodes output arena row s initial hc (fun _ _=>rfl)
  have cacheA : Cached rows count points source nodes output arena row a:=row_cached _ _ _ _ _ _ _ _ initial hi0
  have cacheReady : Cached rows count points source nodes output arena row ready:=
    cached_transfer rows count points source nodes output arena row a ready cacheA (fun _ _=>rfl)
  obtain ⟨tb,b,eb,hb,cb,b0,b15,b16,valuesB,mb,ib,rb⟩:=NLAFFTClientBatchedNodeEvaluationExecution.rowProgram_correct
    K count points (source+row*(2*count)) nodes (output+row*(2*points)) arena hK nodeValues {ready with pc:=0}
      rfl a0 a1 a15 a16 a17 a18 (by omega) (by omega) hOutEnd
        (by simpa only [ready,callResult,relocateState,a,initial,run_memory] using hNodes)
  have eRow:=execute_call K 3 4 (NLAFFTClientBatchedNodeEvaluationExecution.rowProgram K) (by decide) rfl ready b rfl tb eb hb
  have eAll : execute (batchProgram K) (rowAssignments.length+1+(tb+1)) s=some (callResult K 3 4 b) := by
    rw [execute_add,eSetup,Option.bind_some]
    exact eRow
  have hReadyIndex (i : ℕ) (hi : 35600 ≤ i) : ready.indices i=s.indices i := by
    change (run rowAssignments initial).indices i=s.indices i
    apply run_index_outside
    intro a ha
    have hd : ∀ a∈rowAssignments,destination a<35600:=by simp [rowAssignments,destination]
    have he:=hd a ha
    omega
  have cacheB : Cached rows count points source nodes output arena row b:=
    cached_transfer rows count points source nodes output arena row ready b cacheReady (fun i hi=>ib i (by omega))
  refine ⟨rowAssignments.length+1+(tb+1),callResult K 3 4 b,eAll,rfl,?_,
    cached_transfer rows count points source nodes output arena row b _ cacheB (fun _ _=>rfl),?_,?_,?_,?_⟩
  · simp only [rowAssignments,List.length_cons,List.length_nil]
    omega
  · simpa only [ready,callResult,relocateState,a,initial,run_memory] using valuesB
  · intro z hz hs
    exact (mb z hz hs).trans (congrFun (run_memory rowAssignments initial) z)
  · intro i hi
    exact (ib i (by omega)).trans (hReadyIndex i (by omega))
  · intro i hi
    exact (rb i hi).trans (congrFun (run_reals rowAssignments initial) i)

end NLAFFTClientBatchedNodeEvaluationBatchRow
