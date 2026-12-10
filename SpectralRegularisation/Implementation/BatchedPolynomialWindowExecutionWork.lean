module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowBodyWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialWindowExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedPolynomialWindowProgram NLABatchedPolynomialWindowData
open NLABatchedPolynomialWindowControl NLABatchedPolynomialWindowReady
open NLABatchedPolynomialWindowFrames NLABatchedPolynomialWindowState
open NLABatchedPolynomialWindowInvariant NLABatchedPolynomialWindowBody

theorem panelProgram_length : panelProgram.length=95 := by decide

theorem loop_execute (L : Layout) (initial s : MachineState)
    (hpc : s.pc=address 1) (hInv : Invariant L initial 0 s)
    (hBefore : L.source+2*(L.sourceRows*L.rowStride+L.sourceCols*L.colStride+L.sourceCount) ≤ L.output)
    (hShift : L.shift+L.sourceCount ≤ L.outCount) :
    ∃ ticks t, execute panelProgram ticks s=some t ∧ t.pc=address 15 ∧
      Invariant L initial (L.outRows*L.outCols) t ∧
      ticks ≤ L.outRows*L.outCols*(8*L.outCount+12*L.sourceCount+41)+1 := by
  let Inv := Invariant L initial
  have hBody : ∀ (done : ℕ) (u : MachineState), done<L.outRows*L.outCols → u.pc=address 1 →
      u.indices 12711=done → u.indices 12726=L.outRows*L.outCols → u.indices 12720=1 → Inv done u →
      ∃ (ticks : ℕ) (v : MachineState), execute panelProgram ticks {u with pc:=address 2}=some v ∧
        ticks ≤ 8*L.outCount+12*L.sourceCount+39 ∧
        panelProgram[v.pc]?=some (.indexAdd 12711 12711 12720 (address 1)) ∧
        v.indices 12711=done ∧ v.indices 12726=L.outRows*L.outCols ∧ v.indices 12720=1 ∧
        Inv (done+1) (countedLoopBump v 12711 12720 (address 1)) := by
    intro done u hd _ _ _ _ hu
    exact body_execute L initial {u with pc:=address 2} done hd rfl
      (invariant_pc L initial done (address 2) u hu) hBefore hShift
  obtain ⟨ticks,t,he,hpt,hd,hE,hOne,hFinal,ht⟩ :=
    countedLoop_execution_at panelProgram 12711 12726 12720 (address 1) (address 2)
      (address 15) (L.outRows*L.outCols) (8*L.outCount+12*L.sourceCount+39)
      (by decide) (by decide) guard_instruction Inv hBody (L.outRows*L.outCols) 0 s
      (by omega) hpc hInv.cached.pointers.counter hInv.cached.params.entries hInv.cached.params.one hInv
  have hI : Invariant L initial (L.outRows*L.outCols) t := by
    refine ⟨?_,hFinal.completed,hFinal.memoryFrame,hFinal.indexFrame,hFinal.realFrame⟩
    exact cached_transfer L (L.outRows*L.outCols)
      ((L.outRows*L.outCols)/L.outCols) ((L.outRows*L.outCols)%L.outCols)
      {t with pc:=address 1} t hFinal.cached (fun _ _ => rfl)
  exact ⟨ticks,t,he,hpt,hI,by simpa only [Nat.add_assoc] using ht⟩

/-- A fixed 95-entry program gathers shifted, clipped polynomial windows from
ordinary strided word arrays. Every cell is zeroed and every branch is charged. -/
theorem panelProgram_correct (L : Layout) (s : MachineState) (hpc : s.pc=0)
    (hi : Inputs L s)
    (hBefore : L.source+2*(L.sourceRows*L.rowStride+L.sourceCols*L.colStride+L.sourceCount) ≤ L.output)
    (hShift : L.shift+L.sourceCount ≤ L.outCount) :
    ∃ ticks t, execute panelProgram ticks s=some t ∧ Halted panelProgram t ∧ t.pc=address 16 ∧
      ticks ≤ L.outRows*L.outCols*(8*L.outCount+12*L.sourceCount+41)+42 ∧
      Completed L t.memory s.memory (L.outRows*L.outCols) ∧
      t.indices 0=L.outRows ∧ t.indices 1=L.outCols ∧ t.indices 2=L.outCount ∧
      t.indices 15=L.output ∧ t.indices 16=outputCursor L (L.outRows*L.outCols) ∧
      (∀ z, z < L.output ∨ L.output+2*L.outCount*(L.outRows*L.outCols) ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 12800 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ready,hes,hpr,hcr,hsm,hsr,hsi⟩ := setup_execute L s hpc hi
  have hInv : Invariant L s 0 ready := by
    refine ⟨?_,?_,?_,hsi,?_⟩
    · simpa only [Nat.zero_div,Nat.zero_mod] using hcr
    · intro entry he
      omega
    · intro z hz
      exact congrFun hsm z
    · intro i hi
      exact congrFun hsr i
  obtain ⟨tl,u,hel,hpu,hlu,htl⟩ := loop_execute L s ready hpr hInv hBefore hShift
  have hKeeps : ∀ a∈returnAssignments, ¬paramSlot (destination a) := by
    simp [returnAssignments,destination,paramSlot]
  obtain ⟨t,her,hpt,hptParams,hrm,hrr,hrindices⟩ := settings_execute returnAssignments 15 16
    (by decide) rfl hKeeps L u hpu hlu.cached.params
  have hReturn : execute panelProgram 6 u=some t := by simpa [returnAssignments] using her
  have hExec : execute panelProgram (35+tl+6) s=some t := by
    rw [execute_add,execute_add,hes,Option.bind_some,hel,Option.bind_some]
    exact hReturn
  obtain ⟨h0,h1,h2,h15,h16⟩ := return_ready L (L.outRows*L.outCols)
    ((L.outRows*L.outCols)/L.outCols) ((L.outRows*L.outCols)%L.outCols) u hlu.cached
  refine ⟨35+tl+6,t,hExec,program_halted t hpt,hpt,by omega,?_,?_,?_,?_,?_,?_,?_,
    (execute_frames _ s _ hExec).1,(execute_frames _ s _ hExec).2⟩
  · rw [hrm]
    exact hlu.completed
  · rw [hrindices];exact h0
  · rw [hrindices];exact h1
  · rw [hrindices];exact h2
  · rw [hrindices];exact h15
  · rw [hrindices];exact h16
  · intro z hz
    exact (congrFun hrm z).trans (hlu.memoryFrame z hz)

theorem panelProgram_in_caller (before after : Program) (stop : Instruction)
    (L : Layout) (s : MachineState) (hpc : s.pc=before.length) (hi : Inputs L s)
    (hBefore : L.source+2*(L.sourceRows*L.rowStride+L.sourceCols*L.colStride+L.sourceCount) ≤ L.output)
    (hShift : L.shift+L.sourceCount ≤ L.outCount) :
    ∃ ticks t, execute (embedProgram before panelProgram after stop) ticks s=some t ∧
      (embedProgram before panelProgram after stop)[t.pc]?=some stop ∧
      t.pc=before.length+address 16 ∧
      ticks ≤ L.outRows*L.outCols*(8*L.outCount+12*L.sourceCount+41)+42 ∧
      Completed L t.memory s.memory (L.outRows*L.outCols) ∧
      t.indices 0=L.outRows ∧ t.indices 1=L.outCols ∧ t.indices 2=L.outCount ∧
      t.indices 15=L.output ∧ t.indices 16=outputCursor L (L.outRows*L.outCols) ∧
      (∀ z, z < L.output ∨ L.output+2*L.outCount*(L.outRows*L.outCols) ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 12800 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState := {s with pc:=0}
  have hiInitial : Inputs L initial := by
    rcases hi with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h15,h16⟩
    exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h15,h16⟩
  obtain ⟨ticks,t,he,hh,hpt,ht,hw,h0,h1,h2,h15,h16,hm,hi,hr⟩ :=
    panelProgram_correct L initial rfl hiInitial hBefore hShift
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length t,?_,?_,?_,ht,hw,h0,h1,h2,h15,h16,hm,hi,hr⟩
  · simpa only [hStart] using embedProgram_execute before panelProgram after stop ticks initial t he
  · exact embedProgram_halt_target before panelProgram after stop t hh
  · change before.length+t.pc=before.length+address 16
    rw [hpt]

end NLABatchedPolynomialWindowExecution
