module

/- Attributed source port of BatchedNodeInterpolationLoopWork; original pinned source SHA256 a1e75b2344eca3451ce828e1d84118cb90282c4e4e6f476db748308dfc521307. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeInterpolationBodyWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedNodeInterpolationLoop
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedNodeInterpolationProgram NLAFFTClientBatchedNodeInterpolationInvariant
open NLAFFTClientBatchedNodeInterpolationControl NLAFFTClientBatchedNodeInterpolationBody
open NLAFFTClientPolynomialCoefficientArrayView

def batchClock (K rows n : ℕ) : ℕ:=rows*(NLAFFTClientBatchedNodeInterpolationExecution.rowClock K n+12)+20

theorem loop_execute (K rows n nodes values output arena : ℕ) (hK : 32 ≤ K)
    (points : ℕ → ℂ) (hDistinct : Set.InjOn points (↑(Finset.range n))) (initial s : MachineState)
    (hNodeBefore : nodes+2*n ≤ output) (hValuesBefore : values+rows*(2*n) ≤ output)
    (hOutputBefore : output+rows*(2*n) ≤ arena)
    (hPoints : ∀ i<n,NLAPolynomialDegree.readComplex initial.memory nodes i=points i)
    (hp : s.pc=address K 1) (hInv : Invariant K rows n nodes values output arena points initial 0 s) :
    ∃ ticks t,execute (batchProgram K) ticks s=some t ∧ t.pc=address K 6 ∧
      Invariant K rows n nodes values output arena points initial rows t ∧
      ticks ≤ rows*(NLAFFTClientBatchedNodeInterpolationExecution.rowClock K n+12)+1 := by
  let Inv:=Invariant K rows n nodes values output arena points initial
  have hBody : ∀ (row : ℕ) (u : MachineState),row<rows → u.pc=address K 1 →
      u.indices 34506=row → u.indices 34500=rows → u.indices 34598=1 → Inv row u →
      ∃ ticks v,execute (batchProgram K) ticks {u with pc:=address K 2}=some v ∧
        ticks ≤ NLAFFTClientBatchedNodeInterpolationExecution.rowClock K n+10 ∧
        (batchProgram K)[v.pc]?=some (.indexAdd 34506 34506 34598 (address K 1)) ∧
        v.indices 34506=row ∧ v.indices 34500=rows ∧ v.indices 34598=1 ∧
        Inv (row+1) (countedLoopBump v 34506 34598 (address K 1)) := by
    intro row u hr _ _ _ _ hi
    exact body_execute K rows n nodes values output arena row hK points hDistinct initial
      {u with pc:=address K 2} hr hNodeBefore hValuesBefore hOutputBefore hPoints rfl
        (invariant_pc K rows n nodes values output arena row (address K 2) points initial u hi)
  obtain ⟨ticks,t,he,pt,_row,_rows,_one,hFinal,ht⟩:=
    countedLoop_execution_at (batchProgram K) 34506 34500 34598 (address K 1) (address K 2) (address K 6)
      rows (NLAFFTClientBatchedNodeInterpolationExecution.rowClock K n+10) (by decide) (by decide)
        (guard_instruction K) Inv hBody rows 0 s (by omega) hp hInv.cached.counter_eq hInv.cached.rows_eq
          hInv.cached.one_eq hInv
  have hi : Invariant K rows n nodes values output arena points initial rows t :=
    ⟨cached_transfer rows n nodes values output arena rows {t with pc:=address K 1} t hFinal.cached
      (fun _ _=>rfl),hFinal.completed,hFinal.memoryFrame,hFinal.indexFrame,hFinal.realFrame⟩
  exact ⟨ticks,t,he,pt,hi,by simpa only [Nat.add_assoc] using ht⟩

theorem batchProgram_correct (K rows n nodes values output arena : ℕ) (hK : 32 ≤ K)
    (points : ℕ → ℂ) (hDistinct : Set.InjOn points (↑(Finset.range n)))
    (s : MachineState) (hp : s.pc=0) (h0 : s.indices 0=rows) (h1 : s.indices 1=n)
    (h15 : s.indices 15=nodes) (h16 : s.indices 16=values) (h17 : s.indices 17=output) (h18 : s.indices 18=arena)
    (hNodeBefore : nodes+2*n ≤ output) (hValuesBefore : values+rows*(2*n) ≤ output)
    (hOutputBefore : output+rows*(2*n) ≤ arena)
    (hPoints : ∀ i<n,NLAPolynomialDegree.readComplex s.memory nodes i=points i) :
    ∃ ticks t,execute (batchProgram K) ticks s=some t ∧ Halted (batchProgram K) t ∧ t.pc=address K 7 ∧
      ticks ≤ batchClock K rows n ∧ t.indices 0=rows ∧ t.indices 1=n ∧ t.indices 15=output ∧
      t.indices 16=output+rows*(2*n) ∧
      (∀ row<rows,rowPolynomial t.memory output n row=rowInterpolant n values row points s.memory) ∧
      (∀ z,(z<output ∨ output+rows*(2*n) ≤ z) →
        (z<arena ∨ NLAFFTClientPolynomialInterpolationLayout.endAddress K n arena ≤ z) → t.memory z=s.memory z) ∧
      (∀ i,34700 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ready,er,pr,ir⟩:=setup_execute K rows n nodes values output arena points s hp h0 h1 h15 h16 h17 h18
  obtain ⟨tl,u,el,pu,iu,cl⟩:=loop_execute K rows n nodes values output arena hK points hDistinct s ready
    hNodeBefore hValuesBefore hOutputBefore hPoints pr ir
  let v:=run returnAssignments {u with pc:=0}
  obtain ⟨ev,hv,_⟩:=program_correct returnAssignments {u with pc:=0} rfl
  have eReturn:=execute_call K 6 7 (program returnAssignments) (by decide) rfl u v pu returnAssignments.length ev hv
  have eReturnFive : execute (batchProgram K) 5 u=some (callResult K 6 7 v):=by
    simpa [returnAssignments] using eReturn
  have eAll : execute (batchProgram K) (14+tl+5) s=some (callResult K 6 7 v) := by
    rw [execute_add,execute_add,er,Option.bind_some,el,Option.bind_some]
    exact eReturnFive
  have hMemory : (callResult K 6 7 v).memory=u.memory:=run_memory returnAssignments {u with pc:=0}
  obtain ⟨v0,v1,v15,v16⟩:=return_ready rows n nodes values output arena rows u iu.cached
  refine ⟨14+tl+5,callResult K 6 7 v,eAll,program_halted K _ rfl,rfl,?_,v0,v1,v15,v16,?_,?_,?_,?_⟩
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

end NLAFFTClientBatchedNodeInterpolationLoop
