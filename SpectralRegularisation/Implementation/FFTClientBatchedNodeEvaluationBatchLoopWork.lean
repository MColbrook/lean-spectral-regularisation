module

/- Attributed source port of BatchedNodeEvaluationBatchLoopWork; original pinned source SHA256 081a0e34834931fbee9597ddbb509f35ea613d6e190a76250d1b7fb2f1bf138d. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeEvaluationBatchBodyWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedNodeEvaluationBatchLoop
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedNodeEvaluationBatchProgram NLAFFTClientBatchedNodeEvaluationBatchInvariant
open NLAFFTClientBatchedNodeEvaluationBatchControl NLAFFTClientBatchedNodeEvaluationBatchBody
open NLAFFTClientPolynomialCoefficientArrayView

def batchClock (K rows count points : ℕ) : ℕ:=rows*(NLAFFTClientBatchedNodeEvaluationExecution.rowClock K count points+13)+23

theorem loop_execute (K rows count points source nodes output arena : ℕ) (hK : 32 ≤ K)
    (nodeValues : ℕ → ℂ) (initial s : MachineState)
    (hValuesBefore : source+rows*(2*count) ≤ output) (hNodeBefore : nodes+2*points ≤ output)
    (hOutputBefore : output+rows*(2*points) ≤ arena)
    (hPoints : ∀ i<points,NLAPolynomialDegree.readComplex initial.memory nodes i=nodeValues i)
    (hp : s.pc=address K 1) (hInv : Invariant K rows count points source nodes output arena nodeValues initial 0 s) :
    ∃ ticks t,execute (batchProgram K) ticks s=some t ∧ t.pc=address K 6 ∧
      Invariant K rows count points source nodes output arena nodeValues initial rows t ∧
      ticks ≤ rows*(NLAFFTClientBatchedNodeEvaluationExecution.rowClock K count points+13)+1 := by
  let Inv:=Invariant K rows count points source nodes output arena nodeValues initial
  have hBody : ∀ (row : ℕ) (u : MachineState),row<rows → u.pc=address K 1 →
      u.indices 35606=row → u.indices 35600=rows → u.indices 35698=1 → Inv row u →
      ∃ ticks v,execute (batchProgram K) ticks {u with pc:=address K 2}=some v ∧
        ticks ≤ NLAFFTClientBatchedNodeEvaluationExecution.rowClock K count points+11 ∧
        (batchProgram K)[v.pc]?=some (.indexAdd 35606 35606 35698 (address K 1)) ∧
        v.indices 35606=row ∧ v.indices 35600=rows ∧ v.indices 35698=1 ∧
        Inv (row+1) (countedLoopBump v 35606 35698 (address K 1)) := by
    intro row u hr _ _ _ _ hi
    exact body_execute K rows count points source nodes output arena row hK nodeValues initial
      {u with pc:=address K 2} hr hValuesBefore hNodeBefore hOutputBefore hPoints rfl
        (invariant_pc K rows count points source nodes output arena row (address K 2) nodeValues initial u hi)
  obtain ⟨ticks,t,he,pt,_row,_rows,_one,hFinal,ht⟩:=
    countedLoop_execution_at (batchProgram K) 35606 35600 35698 (address K 1) (address K 2) (address K 6)
      rows (NLAFFTClientBatchedNodeEvaluationExecution.rowClock K count points+11) (by decide) (by decide)
        (guard_instruction K) Inv hBody rows 0 s (by omega) hp hInv.cached.counter_eq hInv.cached.rows_eq
          hInv.cached.one_eq hInv
  have hi : Invariant K rows count points source nodes output arena nodeValues initial rows t :=
    ⟨cached_transfer rows count points source nodes output arena rows {t with pc:=address K 1} t hFinal.cached
      (fun _ _=>rfl),hFinal.completed,hFinal.memoryFrame,hFinal.indexFrame,hFinal.realFrame⟩
  exact ⟨ticks,t,he,pt,hi,by simpa only [Nat.add_assoc] using ht⟩

theorem batchProgram_correct (K rows count points source nodes output arena : ℕ) (hK : 32 ≤ K)
    (nodeValues : ℕ → ℂ)
    (s : MachineState) (hp : s.pc=0) (h0 : s.indices 0=rows) (h1 : s.indices 1=count) (h2 : s.indices 2=points)
    (h15 : s.indices 15=source) (h16 : s.indices 16=nodes) (h17 : s.indices 17=output) (h18 : s.indices 18=arena)
    (hValuesBefore : source+rows*(2*count) ≤ output) (hNodeBefore : nodes+2*points ≤ output)
    (hOutputBefore : output+rows*(2*points) ≤ arena)
    (hPoints : ∀ i<points,NLAPolynomialDegree.readComplex s.memory nodes i=nodeValues i) :
    ∃ ticks t,execute (batchProgram K) ticks s=some t ∧ Halted (batchProgram K) t ∧ t.pc=address K 7 ∧
      ticks ≤ batchClock K rows count points ∧ t.indices 0=rows ∧ t.indices 1=count ∧ t.indices 2=points ∧ t.indices 15=output ∧
      t.indices 16=output+rows*(2*points) ∧
      (∀ row<rows,∀ i<points,NLAPolynomialDegree.readComplex t.memory output (row*points+i)=
        (rowPolynomial s.memory source count row).eval (nodeValues i)) ∧
      (∀ z,(z<output ∨ output+rows*(2*points) ≤ z) →
        (z<arena ∨ NLAFFTClientBatchedNodeEvaluationExecution.scratchEnd K count points arena ≤ z) → t.memory z=s.memory z) ∧
      (∀ i,35800 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ready,er,pr,ir⟩:=setup_execute K rows count points source nodes output arena nodeValues s hp h0 h1 h2 h15 h16 h17 h18
  obtain ⟨tl,u,el,pu,iu,cl⟩:=loop_execute K rows count points source nodes output arena hK nodeValues s ready
    hValuesBefore hNodeBefore hOutputBefore hPoints pr ir
  let v:=run returnAssignments {u with pc:=0}
  obtain ⟨ev,hv,_⟩:=program_correct returnAssignments {u with pc:=0} rfl
  have eReturn:=execute_call K 6 7 (program returnAssignments) (by decide) rfl u v pu returnAssignments.length ev hv
  have eReturnSix : execute (batchProgram K) 6 u=some (callResult K 6 7 v):=by
    simpa [returnAssignments] using eReturn
  have eAll : execute (batchProgram K) (16+tl+6) s=some (callResult K 6 7 v) := by
    rw [execute_add,execute_add,er,Option.bind_some,el,Option.bind_some]
    exact eReturnSix
  have hMemory : (callResult K 6 7 v).memory=u.memory:=run_memory returnAssignments {u with pc:=0}
  obtain ⟨v0,v1,v2,v15,v16⟩:=return_ready rows count points source nodes output arena rows u iu.cached
  refine ⟨16+tl+6,callResult K 6 7 v,eAll,program_halted K _ rfl,rfl,?_,v0,v1,v2,v15,v16,?_,?_,?_,?_⟩
  · dsimp only [batchClock]
    omega
  · rw [hMemory]
    exact iu.completed
  · intro z hz hs
    exact (congrFun hMemory z).trans (iu.memoryFrame z hz hs)
  · intro i hi
    exact (assignments_high returnAssignments (Or.inr (Or.inr (Or.inr rfl))) {u with pc:=0} i hi).trans
      (iu.indexFrame i hi)
  · intro i hi
    exact (congrFun (run_reals returnAssignments {u with pc:=0}) i).trans (iu.realFrame i hi)

end NLAFFTClientBatchedNodeEvaluationBatchLoop
