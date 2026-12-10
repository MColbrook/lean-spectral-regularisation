module

/- Attributed source port of BatchedRowReverseExecutionWork; original pinned source SHA256 807c3a1be0db4bbc9e007d77fcabb09dc491102926f283e3fd0c750e0a097f60. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedRowReverseBodyWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedRowReverseExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedRowReverseProgram NLAFFTClientBatchedRowReverseData NLAFFTClientBatchedRowReverseControl NLAFFTClientBatchedRowReverseBody

theorem loop_execute (rows count source output : ℕ)
    (initial s : MachineState)
    (hSeparate : source+rows*(2*count) ≤ output ∨ output+rows*(2*count) ≤ source)
    (hpc : s.pc=address 1) (hInv : Invariant rows count source output initial 0 s) :
    ∃ ticks t, execute rowReverseProgram ticks s=some t ∧ t.pc=address 6 ∧
      Invariant rows count source output initial rows t ∧
      ticks ≤ rows*(11*count+17)+1 := by
  let Inv := Invariant rows count source output initial
  have hBody : ∀ (row : ℕ) (u : MachineState), row < rows → u.pc=address 1 →
      u.indices 28144=row → u.indices 28140=rows → u.indices 28151=1 → Inv row u →
      ∃ (ticks : ℕ) (v : MachineState), execute rowReverseProgram ticks {u with pc:=address 2}=some v ∧
        ticks ≤ 11*count+15 ∧ rowReverseProgram[v.pc]?=some (.indexAdd 28144 28144 28151 (address 1)) ∧
        v.indices 28144=row ∧ v.indices 28140=rows ∧ v.indices 28151=1 ∧
        Inv (row+1) (countedLoopBump v 28144 28151 (address 1)) := by
    intro row u hr _ _ _ _ hi
    exact body_execute rows count source output row initial {u with pc:=address 2}
      hr hSeparate rfl (invariant_pc rows count source output row (address 2) initial u hi)
  obtain ⟨ticks,t,he,hpt,hrow,hrows,hone,hFinal,ht⟩ :=
    countedLoop_execution_at rowReverseProgram 28144 28140 28151 (address 1) (address 2) (address 6)
      rows (11*count+15) (by decide) (by decide) guard_instruction Inv hBody rows 0 s (by omega)
      hpc hInv.cached.counter_eq hInv.cached.rows_eq hInv.cached.one_eq hInv
  have hI : Invariant rows count source output initial rows t := by
    refine ⟨?_,hFinal.reversed,hFinal.memoryFrame,hFinal.indexFrame,hFinal.realFrame⟩
    exact cached_transfer rows count source output rows {t with pc:=address 1} t
      hFinal.cached (fun _ _ => rfl)
  exact ⟨ticks,t,he,hpt,hI,by simpa only [Nat.add_assoc] using ht⟩

/-- Fixed ordinary-row coefficient reversal with every setup, scalar call,
loop test and return charged. No reversed table or trace is supplied. -/
theorem rowReverseProgram_correct (rows count source output : ℕ)
    (s : MachineState) (hpc : s.pc=0) (hR : s.indices 0=rows) (hC : s.indices 1=count)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output)
    (hSeparate : source+rows*(2*count) ≤ output ∨ output+rows*(2*count) ≤ source) :
    ∃ ticks t, execute rowReverseProgram ticks s=some t ∧ Halted rowReverseProgram t ∧ t.pc=address 7 ∧
      ticks ≤ rows*(11*count+17)+20 ∧
      Reversed s.memory t.memory source output rows count ∧
      t.indices 0=rows ∧ t.indices 1=count ∧ t.indices 15=output ∧
      t.indices 16=output+rows*(2*count) ∧
      (∀ z, z < output ∨ output+rows*(2*count) ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 28160 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ready,hes,hpr,hInv⟩ := setup_execute rows count source output s
    hpc hR hC hSource hOutput
  obtain ⟨tl,u,hel,hpu,hFinal,htl⟩ := loop_execute rows count source output s ready
    hSeparate hpr hInv
  let v:=run returnAssignments {u with pc:=0}
  obtain ⟨her,hhr,hpvr⟩ := program_correct returnAssignments {u with pc:=0} rfl
  have hReturn := execute_call 6 7 (program returnAssignments) (by decide) rfl u v hpu returnAssignments.length her hhr
  have hReturnFive : execute rowReverseProgram 5 u=some (callResult 6 7 v) := by
    simpa [returnAssignments] using hReturn
  have hExec : execute rowReverseProgram (14+tl+5) s=some (callResult 6 7 v) := by
    rw [execute_add,execute_add,hes,Option.bind_some,hel,Option.bind_some]
    exact hReturnFive
  have hMemory : (callResult 6 7 v).memory=u.memory := run_memory returnAssignments {u with pc:=0}
  have hValues : (callResult 6 7 v).indices 0=rows ∧ (callResult 6 7 v).indices 1=count ∧
      (callResult 6 7 v).indices 15=output ∧ (callResult 6 7 v).indices 16=output+rows*(2*count) :=
    return_ready rows count source output rows u hFinal.cached
  refine ⟨14+tl+5,callResult 6 7 v,hExec,program_halted _ rfl,rfl,by omega,?_,
    hValues.1,hValues.2.1,hValues.2.2.1,hValues.2.2.2,?_,
    (execute_frames _ s _ hExec).1,(execute_frames _ s _ hExec).2⟩
  · rw [hMemory]
    exact hFinal.reversed
  · intro z hz
    exact (congrFun hMemory z).trans (hFinal.memoryFrame z hz)

theorem rowReverseProgram_in_caller (before after : Program) (stop : Instruction)
    (rows count source output : ℕ)
    (s : MachineState) (hpc : s.pc=before.length) (hR : s.indices 0=rows) (hC : s.indices 1=count)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output)
    (hSeparate : source+rows*(2*count) ≤ output ∨ output+rows*(2*count) ≤ source) :
    ∃ ticks t, execute (embedProgram before rowReverseProgram after stop) ticks s=some t ∧
      (embedProgram before rowReverseProgram after stop)[t.pc]?=some stop ∧
      t.pc=before.length+address 7 ∧ ticks ≤ rows*(11*count+17)+20 ∧
      Reversed s.memory t.memory source output rows count ∧
      t.indices 0=rows ∧ t.indices 1=count ∧ t.indices 15=output ∧
      t.indices 16=output+rows*(2*count) ∧
      (∀ z, z < output ∨ output+rows*(2*count) ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 28160 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨ticks,t,he,hh,hpt,ht,hw,h0,h1,h15,h16,hm,hi,hr⟩ := rowReverseProgram_correct
    rows count source output initial rfl hR hC hSource hOutput
    hSeparate
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length t,?_,?_,?_,ht,hw,h0,h1,h15,h16,hm,hi,hr⟩
  · simpa only [hStart] using embedProgram_execute before rowReverseProgram after stop ticks initial t he
  · exact embedProgram_halt_target before rowReverseProgram after stop t hh
  · change before.length+t.pc=before.length+address 7
    rw [hpt]

end NLAFFTClientBatchedRowReverseExecution
