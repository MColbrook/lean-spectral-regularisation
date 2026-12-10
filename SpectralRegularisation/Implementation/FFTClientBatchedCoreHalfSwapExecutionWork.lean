module

/- Attributed source port of BatchedCoreHalfSwapExecutionWork; original pinned source SHA256 f0cb9e89962e88d4e214172edc210d3d0e2a34deb3ee24f56e2b8318e6a20730. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreHalfSwapBodyWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreHalfSwapExecution
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreHalfSwapProgram NLAFFTClientBatchedCoreHalfSwapData
open NLAFFTClientBatchedCoreHalfSwapControl NLAFFTClientBatchedCoreHalfSwapBody

theorem loop_execute (E h source output : ℕ) (initial s : MachineState)
    (hBefore : source+4*h*E ≤ output) (hpc : s.pc=address 1)
    (hInv : Invariant E h source output initial 0 s) :
    ∃ ticks t, execute swapProgram ticks s=some t ∧ t.pc=address 7 ∧
      Invariant E h source output initial E t ∧ ticks ≤ E*(24*h+26)+1 := by
  let Inv := Invariant E h source output initial
  have hBody : ∀ (row : ℕ) (u : MachineState), row<E → u.pc=address 1 →
      u.indices 12304=row → u.indices 12300=E → u.indices 12306=1 → Inv row u →
      ∃ (ticks : ℕ) (v : MachineState), execute swapProgram ticks {u with pc:=address 2}=some v ∧
        ticks ≤ 24*h+24 ∧ swapProgram[v.pc]?=some (.indexAdd 12304 12304 12306 (address 1)) ∧
        v.indices 12304=row ∧ v.indices 12300=E ∧ v.indices 12306=1 ∧
        Inv (row+1) (countedLoopBump v 12304 12306 (address 1)) := by
    intro row u hr hpc hrow hE h1 hI
    exact body_execute E h source output row initial {u with pc:=address 2}
      hBefore hr rfl (invariant_pc E h source output row (address 2) initial u hI)
  obtain ⟨ticks,t,he,hpcFinal,hrowFinal,hEFinal,h1Final,hIFinal,ht⟩ :=
    countedLoop_execution_at swapProgram 12304 12300 12306 (address 1) (address 2)
      (address 7) E (24*h+24) (by decide) (by decide) guard_instruction Inv hBody E 0 s
      (by omega) hpc hInv.cached.counter hInv.cached.entries hInv.cached.one hInv
  have hI : Invariant E h source output initial E t := by
    rcases hIFinal with ⟨hc,hs,hm,hi,hr⟩
    rcases hc with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩
    exact ⟨⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩,hs,hm,hi,hr⟩
  exact ⟨ticks,t,he,hpcFinal,hI,by simpa only [Nat.add_assoc] using ht⟩

/-- Ordinary coefficient-array half exchange, including all zero dimensions.
Every setup, copy, loop guard and counter update executes and is charged. -/
theorem swapProgram_correct (E h source output : ℕ) (s : MachineState)
    (hBefore : source+4*h*E ≤ output) (hpc : s.pc=0)
    (hE : s.indices 0=E) (hh : s.indices 1=h)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) :
    ∃ ticks t, execute swapProgram ticks s=some t ∧ Halted swapProgram t ∧
      ticks ≤ E*(24*h+26)+11 ∧ Swapped t.memory s.memory source output E h ∧
      (∀ z, z<output ∨ output+4*h*E ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 12400 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  have hStart : s.pc=address 0 := by simpa [address] using hpc
  obtain ⟨ready,heSetup,hpcReady,hInv⟩ := setup_execute E h source output s hStart hE hh hSource hOutput
  obtain ⟨tl,t,heLoop,hpcFinal,hIFinal,ht⟩ := loop_execute E h source output s ready hBefore hpcReady hInv
  have hExec : execute swapProgram (10+tl) s=some t := by
    rw [execute_add,heSetup,Option.bind_some]
    exact heLoop
  exact ⟨10+tl,t,hExec,program_halted t hpcFinal,by omega,hIFinal.swapped,
    hIFinal.memoryFrame,hIFinal.indexFrame,hIFinal.realFrame⟩

theorem swapProgram_in_caller (before after : Program) (stop : Instruction)
    (E h source output : ℕ) (s : MachineState)
    (hBefore : source+4*h*E ≤ output) (hpc : s.pc=before.length)
    (hE : s.indices 0=E) (hh : s.indices 1=h)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) :
    ∃ ticks t, execute (embedProgram before swapProgram after stop) ticks s=some t ∧
      (embedProgram before swapProgram after stop)[t.pc]?=some stop ∧
      ticks ≤ E*(24*h+26)+11 ∧ Swapped t.memory s.memory source output E h ∧
      (∀ z, z<output ∨ output+4*h*E ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 12400 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨ticks,t,he,hh',ht,hWords,hMem,hIdx,hReals⟩ :=
    swapProgram_correct E h source output initial hBefore rfl hE hh hSource hOutput
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length t,?_,?_,ht,hWords,hMem,hIdx,hReals⟩
  · simpa only [hStart] using embedProgram_execute before swapProgram after stop ticks initial t he
  · exact embedProgram_halt_target before swapProgram after stop t hh'

end NLAFFTClientBatchedCoreHalfSwapExecution
