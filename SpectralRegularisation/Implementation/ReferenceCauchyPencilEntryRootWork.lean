module

public import SpectralRegularisation.Implementation.ReferenceCauchyPencilEntryLoopWork

@[expose] public section

/-! Ordinary word root and arbitrary caller for the physical I-S entry writer. Empty vectors
terminate without inspecting source words. -/
noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilEntry
open DeterministicSpectralRegularisation NLAPolynomialDegree NLARealRegisterFrames

theorem entryReady_keeps_inputs (s : MachineState) (r : ℕ) (hr : r<43007) :
    (entryReady s).indices r=s.indices r := by
  simp [entryReady,constantsReady,show r≠43007 by omega,show r≠43008 by omega,
    show r≠43009 by omega,show r≠43010 by omega]

theorem entry_high_frames (initial final : MachineState) (ticks : ℕ)
    (hRun : execute entryProgram ticks initial=some final) :
    (∀ r,43100≤r → final.indices r=initial.indices r) ∧
    (∀ r,12≤r → final.registers r=initial.registers r) := by
  have hIndex : programIndexWritesBelow entryProgram 43100 := by
    unfold programIndexWritesBelow
    decide
  have hReal : programRealWritesBelow entryProgram 12 := by
    unfold programRealWritesBelow
    decide
  exact ⟨execute_keeps_large_indices entryProgram 43100 ticks initial final hIndex hRun,
    execute_keeps_large_reals entryProgram 12 ticks initial final hReal hRun⟩

theorem entryStandalone : EntryStandaloneClaim := by
  intro N k row column values table initial hp hN hK hR hC hV hT hValid hSeparate
  obtain ⟨tp,hPrefix,hPrefixClock⟩:=entryReady_execute initial hp
  have hData : EntryData N k row column values table initial.memory initial.indices 0 (entryReady initial) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (entryReady_keeps_inputs initial 43000 (by omega)).trans hN
    · exact (entryReady_keeps_inputs initial 43001 (by omega)).trans hK
    · exact (entryReady_keeps_inputs initial 43002 (by omega)).trans hR
    · exact (entryReady_keeps_inputs initial 43003 (by omega)).trans hC
    · exact (entryReady_keeps_inputs initial 43004 (by omega)).trans hV
    · exact (entryReady_keeps_inputs initial 43005 (by omega)).trans hT
    · simp [entryReady,constantsReady]
    · simp [entryReady,constantsReady]
    · simp [entryReady,constantsReady]
    · simp [entryReady,constantsReady]
    · simp [entryReady,constantsReady,hR,hC]
    · intro node h;omega
    · intro node _;rfl
    · intro address _;rfl
    · exact entryReady_keeps_inputs initial
  have finish (tail : ℕ) (final : MachineState)
      (hRunTail : execute entryProgram tail (entryReady initial)=some final)
      (hPc : final.pc=30) (hClock : tail≤19*N+1)
      (hFinal : EntryData N k row column values table initial.memory initial.indices N final) :
      ∃ ticks final,execute entryProgram ticks initial=some final ∧ Halted entryProgram final ∧
        ticks≤19*N+10 ∧ EntryPost N k row column values table initial final := by
    have hRun : execute entryProgram (tp+tail) initial=some final := by
      rw [execute_add,hPrefix,Option.bind_some]
      exact hRunTail
    have hHalt : Halted entryProgram final := by simp [Halted,hPc,entryProgram]
    refine ⟨tp+tail,final,hRun,hHalt,by omega,hFinal.counter,hFinal.completed,
      hFinal.sparseFrame,hFinal.lowIndices,(entry_high_frames initial final _ hRun).1,
      (entry_high_frames initial final _ hRun).2⟩
  rcases hValid with hZero|⟨hRow,hColumn⟩
  · let final : MachineState:={entryReady initial with pc:=30}
    have hTail : execute entryProgram 1 (entryReady initial)=some final := by
      simp [execute,step,entryProgram,entryReady,constantsReady,hN,hZero,final]
    apply finish 1 final hTail rfl (by omega)
    simpa only [hZero] using hData.pc_transfer 30
  · obtain ⟨final,hTail,hPc,hFinal⟩:=entry_loop N k row column values table initial.memory initial.indices
      0 (entryReady initial) rfl (by omega) hRow hColumn hSeparate hData
    exact finish (19*(N-0)+1) final hTail hPc (by omega) hFinal

theorem entry_in_caller (before after : Program) (stop : Instruction)
    (N k row column values table : ℕ) (initial : MachineState)
    (hp : initial.pc=before.length) (hN : initial.indices 43000=N) (hK : initial.indices 43001=k)
    (hR : initial.indices 43002=row) (hC : initial.indices 43003=column)
    (hV : initial.indices 43004=values) (hT : initial.indices 43005=table)
    (hValid : N=0 ∨ row<k ∧ column<k)
    (hSeparate : values+2*N≤table ∨ table+2*N*k*k≤values) :
    ∃ ticks final,execute (embedProgram before entryProgram after stop) ticks initial=some final ∧
      (embedProgram before entryProgram after stop)[final.pc]?=some stop ∧
      ticks≤19*N+10 ∧ EntryPost N k row column values table initial final := by
  let start : MachineState:={initial with pc:=0}
  obtain ⟨ticks,out,hRun,hHalt,hClock,hPost⟩:=
    entryStandalone N k row column values table start rfl hN hK hR hC hV hT hValid hSeparate
  have hEmbed:=embedProgram_execute before entryProgram after stop ticks start out hRun
  have hStart : relocateState before.length start=initial := by
    simp only [relocateState,start,Nat.add_zero,Nat.zero_add]
    rw [←hp]
  rw [hStart] at hEmbed
  exact ⟨ticks,relocateState before.length out,hEmbed,
    embedProgram_halt_target before entryProgram after stop out hHalt,hClock,hPost⟩

end NLAReferenceCauchyPencilEntry
