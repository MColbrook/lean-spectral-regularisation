module

public import SpectralRegularisation.Implementation.StridedRowCopyBodyWork

@[expose] public section

noncomputable section
namespace NLAStridedRowCopyExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAStridedRowCopyProgram NLAStridedRowCopyData NLAStridedRowCopyControl NLAStridedRowCopyBody

theorem loop_execute (rows cols sourceStride destinationStride source output : ℕ)
    (initial s : MachineState) (hS : cols ≤ sourceStride) (hD : cols ≤ destinationStride)
    (hSeparate : source+rows*(2*sourceStride) ≤ output ∨ output+rows*(2*destinationStride) ≤ source)
    (hpc : s.pc=address 1) (hInv : Invariant rows cols sourceStride destinationStride source output initial 0 s) :
    ∃ ticks t, execute rowCopyProgram ticks s=some t ∧ t.pc=address 6 ∧
      Invariant rows cols sourceStride destinationStride source output initial rows t ∧
      ticks ≤ rows*(12*cols+16)+1 := by
  let Inv := Invariant rows cols sourceStride destinationStride source output initial
  have hBody : ∀ (row : ℕ) (u : MachineState), row < rows → u.pc=address 1 →
      u.indices 13206=row → u.indices 13200=rows → u.indices 13210=1 → Inv row u →
      ∃ (ticks : ℕ) (v : MachineState), execute rowCopyProgram ticks {u with pc:=address 2}=some v ∧
        ticks ≤ 12*cols+14 ∧ rowCopyProgram[v.pc]?=some (.indexAdd 13206 13206 13210 (address 1)) ∧
        v.indices 13206=row ∧ v.indices 13200=rows ∧ v.indices 13210=1 ∧
        Inv (row+1) (countedLoopBump v 13206 13210 (address 1)) := by
    intro row u hr _ _ _ _ hi
    exact body_execute rows cols sourceStride destinationStride source output row initial {u with pc:=address 2}
      hr hS hD hSeparate rfl (invariant_pc rows cols sourceStride destinationStride source output row (address 2) initial u hi)
  obtain ⟨ticks,t,he,hpt,hrow,hrows,hone,hFinal,ht⟩ :=
    countedLoop_execution_at rowCopyProgram 13206 13200 13210 (address 1) (address 2) (address 6)
      rows (12*cols+14) (by decide) (by decide) guard_instruction Inv hBody rows 0 s (by omega)
      hpc hInv.cached.counter_eq hInv.cached.rows_eq hInv.cached.one_eq hInv
  have hI : Invariant rows cols sourceStride destinationStride source output initial rows t := by
    refine ⟨?_,hFinal.copied,hFinal.memoryFrame,hFinal.indexFrame,hFinal.realFrame⟩
    exact cached_transfer rows cols sourceStride destinationStride source output rows {t with pc:=address 1} t
      hFinal.cached (fun _ _ => rfl)
  exact ⟨ticks,t,he,hpt,hI,by simpa only [Nat.add_assoc] using ht⟩

/-- Uniform exact strided row writeback with every setup, copy and loop step
charged. The input and output have separate ordinary runtime row strides. -/
theorem rowCopyProgram_correct (rows cols sourceStride destinationStride source output : ℕ)
    (s : MachineState) (hpc : s.pc=0) (hR : s.indices 0=rows) (hC : s.indices 1=cols)
    (hS : s.indices 2=sourceStride) (hD : s.indices 3=destinationStride)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output)
    (hSourceWidth : cols ≤ sourceStride) (hDestinationWidth : cols ≤ destinationStride)
    (hSeparate : source+rows*(2*sourceStride) ≤ output ∨ output+rows*(2*destinationStride) ≤ source) :
    ∃ ticks t, execute rowCopyProgram ticks s=some t ∧ Halted rowCopyProgram t ∧ t.pc=address 7 ∧
      ticks ≤ rows*(12*cols+16)+25 ∧
      Copied s.memory t.memory sourceStride destinationStride source output rows cols ∧
      t.indices 0=rows ∧ t.indices 1=cols ∧ t.indices 15=output ∧
      t.indices 16=output+rows*(2*destinationStride) ∧
      (∀ z, z < output ∨ output+rows*(2*destinationStride) ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 13300 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ready,hes,hpr,hInv⟩ := setup_execute rows cols sourceStride destinationStride source output s
    hpc hR hC hS hD hSource hOutput
  obtain ⟨tl,u,hel,hpu,hFinal,htl⟩ := loop_execute rows cols sourceStride destinationStride source output s ready
    hSourceWidth hDestinationWidth hSeparate hpr hInv
  let v:=run returnAssignments {u with pc:=0}
  obtain ⟨her,hhr,hpvr⟩ := program_correct returnAssignments {u with pc:=0} rfl
  have hReturn := execute_call 6 7 (program returnAssignments) (by decide) rfl u v hpu returnAssignments.length her hhr
  have hReturnFive : execute rowCopyProgram 5 u=some (callResult 6 7 v) := by
    simpa [returnAssignments] using hReturn
  have hExec : execute rowCopyProgram (19+tl+5) s=some (callResult 6 7 v) := by
    rw [execute_add,execute_add,hes,Option.bind_some,hel,Option.bind_some]
    exact hReturnFive
  have hMemory : (callResult 6 7 v).memory=u.memory := run_memory returnAssignments {u with pc:=0}
  have hValues : (callResult 6 7 v).indices 0=rows ∧ (callResult 6 7 v).indices 1=cols ∧
      (callResult 6 7 v).indices 15=output ∧ (callResult 6 7 v).indices 16=output+rows*(2*destinationStride) :=
    return_ready rows cols sourceStride destinationStride source output rows u hFinal.cached
  refine ⟨19+tl+5,callResult 6 7 v,hExec,program_halted _ rfl,rfl,by omega,?_,
    hValues.1,hValues.2.1,hValues.2.2.1,hValues.2.2.2,?_,
    (execute_frames _ s _ hExec).1,(execute_frames _ s _ hExec).2⟩
  · rw [hMemory]
    exact hFinal.copied
  · intro z hz
    exact (congrFun hMemory z).trans (hFinal.memoryFrame z hz)

theorem rowCopyProgram_in_caller (before after : Program) (stop : Instruction)
    (rows cols sourceStride destinationStride source output : ℕ)
    (s : MachineState) (hpc : s.pc=before.length) (hR : s.indices 0=rows) (hC : s.indices 1=cols)
    (hS : s.indices 2=sourceStride) (hD : s.indices 3=destinationStride)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output)
    (hSourceWidth : cols ≤ sourceStride) (hDestinationWidth : cols ≤ destinationStride)
    (hSeparate : source+rows*(2*sourceStride) ≤ output ∨ output+rows*(2*destinationStride) ≤ source) :
    ∃ ticks t, execute (embedProgram before rowCopyProgram after stop) ticks s=some t ∧
      (embedProgram before rowCopyProgram after stop)[t.pc]?=some stop ∧
      t.pc=before.length+address 7 ∧ ticks ≤ rows*(12*cols+16)+25 ∧
      Copied s.memory t.memory sourceStride destinationStride source output rows cols ∧
      t.indices 0=rows ∧ t.indices 1=cols ∧ t.indices 15=output ∧
      t.indices 16=output+rows*(2*destinationStride) ∧
      (∀ z, z < output ∨ output+rows*(2*destinationStride) ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 13300 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨ticks,t,he,hh,hpt,ht,hw,h0,h1,h15,h16,hm,hi,hr⟩ := rowCopyProgram_correct
    rows cols sourceStride destinationStride source output initial rfl hR hC hS hD hSource hOutput
    hSourceWidth hDestinationWidth hSeparate
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length t,?_,?_,?_,ht,hw,h0,h1,h15,h16,hm,hi,hr⟩
  · simpa only [hStart] using embedProgram_execute before rowCopyProgram after stop ticks initial t he
  · exact embedProgram_halt_target before rowCopyProgram after stop t hh
  · change before.length+t.pc=before.length+address 7
    rw [hpt]

end NLAStridedRowCopyExecution
