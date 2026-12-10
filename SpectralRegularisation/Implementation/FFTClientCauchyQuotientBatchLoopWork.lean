module

/- Attributed source port of CauchyQuotientBatchLoopWork; original pinned source SHA256 e5ab0d0d2cc16949d12991400c5a492c2a8272457a30d144486a2d3212f90e2f. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyQuotientBatchBodyWork
public import SpectralRegularisation.Implementation.CauchyQuotientBatchClockWork

@[expose] public section
noncomputable section
namespace NLAFFTClientCauchyQuotientBatchLoop
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLACauchyQuotientBatchProgram NLAFFTClientCauchyQuotientBatchInvariant NLAFFTClientCauchyQuotientBatchControl NLAFFTClientCauchyQuotientBatchBody NLACauchyQuotientBatchClock

theorem loop_execute (rows n denominator source output arena : ℕ) (initial s : MachineState)
    (hSourceBefore : source+rows*(2*n) ≤ output) (hDenBefore : denominator+2*n ≤ output)
    (hDen : ∀ i<n,readComplex initial.memory denominator i≠0)
    (hp : s.pc=address 1) (hInv : Invariant rows n denominator source output arena initial 0 s) :
    ∃ ticks t,execute batchProgram ticks s=some t ∧ t.pc=address 6 ∧
      Invariant rows n denominator source output arena initial rows t ∧ ticks ≤ rows*(31*n+20)+1 := by
  let Inv:=Invariant rows n denominator source output arena initial
  have hBody : ∀ (row : ℕ) (u : MachineState),row<rows → u.pc=address 1 →
      u.indices 36006=row → u.indices 36000=rows → u.indices 36098=1 → Inv row u →
      ∃ ticks v,execute batchProgram ticks {u with pc:=address 2}=some v ∧ ticks ≤ 31*n+18 ∧
        batchProgram[v.pc]?=some (.indexAdd 36006 36006 36098 (address 1)) ∧
        v.indices 36006=row ∧ v.indices 36000=rows ∧ v.indices 36098=1 ∧
        Inv (row+1) (countedLoopBump v 36006 36098 (address 1)) := by
    intro row u hr _ _ _ _ hi
    exact body_execute rows n denominator source output arena row initial {u with pc:=address 2}
      hr hSourceBefore hDenBefore hDen rfl (invariant_pc rows n denominator source output arena row (address 2) initial u hi)
  obtain ⟨ticks,t,he,pt,_row,_rows,_one,hFinal,ht⟩:=countedLoop_execution_at batchProgram 36006 36000 36098
    (address 1) (address 2) (address 6) rows (31*n+18) (by decide) (by decide)
      guard_instruction Inv hBody rows 0 s (by omega) hp hInv.cached.counter_eq hInv.cached.rows_eq hInv.cached.one_eq hInv
  have hi : Invariant rows n denominator source output arena initial rows t :=
    ⟨cached_transfer rows n denominator source output arena rows {t with pc:=address 1} t hFinal.cached
      (fun _ _=>rfl),hFinal.completed,hFinal.memoryFrame,hFinal.indexFrame,hFinal.realFrame⟩
  exact ⟨ticks,t,he,pt,hi,by simpa only [Nat.add_assoc] using ht⟩

theorem batchProgram_correct (rows n denominator source output arena : ℕ)
    (s : MachineState) (hp : s.pc=0) (h0 : s.indices 0=rows) (h1 : s.indices 1=n)
    (h15 : s.indices 15=source) (h16 : s.indices 16=denominator) (h17 : s.indices 17=output) (h18 : s.indices 18=arena)
    (hSourceBefore : source+rows*(2*n) ≤ output) (hDenBefore : denominator+2*n ≤ output)
    (hDen : ∀ i<n,readComplex s.memory denominator i≠0) :
    ∃ ticks t,execute batchProgram ticks s=some t ∧ Halted batchProgram t ∧ t.pc=address 7 ∧
      ticks ≤ batchClock rows n ∧ t.indices 0=rows ∧ t.indices 1=n ∧ t.indices 15=output ∧
      t.indices 16=output+rows*(2*n) ∧
      (∀ row<rows,∀ i<n,readComplex t.memory output (row*n+i)=rowQuotient s.memory source denominator n row i) ∧
      (∀ z,(z<output ∨ output+rows*(2*n) ≤ z) → t.memory z=s.memory z) ∧
      (∀ i,36200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,8 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ready,er,pr,ir⟩:=setup_execute rows n denominator source output arena s hp h0 h1 h15 h16 h17 h18
  obtain ⟨tl,u,el,pu,iu,cl⟩:=loop_execute rows n denominator source output arena s ready hSourceBefore hDenBefore hDen pr ir
  let v:=run returnAssignments {u with pc:=0}
  obtain ⟨ev,hv,_⟩:=program_correct returnAssignments {u with pc:=0} rfl
  have eReturn:=execute_call 6 7 (program returnAssignments) (by decide) rfl u v pu returnAssignments.length ev hv
  have eReturnFive : execute batchProgram 5 u=some (callResult 6 7 v):=by simpa [returnAssignments] using eReturn
  have eAll : execute batchProgram (14+tl+5) s=some (callResult 6 7 v) := by
    rw [execute_add,execute_add,er,Option.bind_some,el,Option.bind_some]
    exact eReturnFive
  have hMemory : (callResult 6 7 v).memory=u.memory:=run_memory returnAssignments {u with pc:=0}
  obtain ⟨v0,v1,v15,v16⟩:=return_ready rows n denominator source output arena rows u iu.cached
  refine ⟨14+tl+5,callResult 6 7 v,eAll,program_halted _ rfl,rfl,?_,v0,v1,v15,v16,?_,?_,?_,?_⟩
  · dsimp only [batchClock]
    omega
  · rw [hMemory]
    exact iu.completed
  · intro z hz
    exact (congrFun hMemory z).trans (iu.memoryFrame z hz)
  · intro i hi
    exact (assignments_high returnAssignments (Or.inr (Or.inr (Or.inr rfl))) {u with pc:=0} i hi).trans (iu.indexFrame i hi)
  · intro i hi
    exact (congrFun (run_reals returnAssignments {u with pc:=0}) i).trans (iu.realFrame i hi)
end NLAFFTClientCauchyQuotientBatchLoop
