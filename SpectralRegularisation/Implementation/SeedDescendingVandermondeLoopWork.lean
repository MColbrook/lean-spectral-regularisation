module

public import SpectralRegularisation.Implementation.SeedDescendingVandermondeEntryWork

@[expose] public section

/-! Actual bounded inner and outer loops of the fixed Vandermonde writer. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedDescendingVandermondeLoop
open DeterministicSpectralRegularisation NLASeedDescendingVandermondeProgram
  NLASeedDescendingVandermondeState NLASeedDescendingVandermondeMemory
  NLASeedDescendingVandermondeEntry NLAComplexSelectionMemory

structure OuterInvariant (n nodeBase output i : ℕ) (initial s : MachineState) : Prop
    extends Parameters n nodeBase output s where
  pc : s.pc=address 1
  row : s.indices 98100=i
  words : ∀ t,t < i*n → word s.memory output t=expectedWord n nodeBase initial.memory t
  memory : ∀ x,x < output ∨ output+2*(n*n) ≤ x → s.memory x=initial.memory x

theorem OuterInvariant.pc_reset {n nodes output i : ℕ} {initial s : MachineState}
    (h : OuterInvariant n nodes output i initial s) :
    OuterInvariant n nodes output i initial {s with pc:=address 1} :=
  ⟨h.toParameters.pc_transfer _,rfl,h.row,h.words,h.memory⟩

theorem row_start (n nodes output i : ℕ) (initial s : MachineState)
    (h : OuterInvariant n nodes output i initial s) (hi : i < n) :
    ∃ mid,execute vandermondeProgram 5 s=some mid ∧
      Invariant n nodes output i 0 initial mid := by
  let s2 : MachineState:={s with pc:=address 2}
  let mid : MachineState:=callResult 2 3 (rowState s)
  have heGuard:=guard_execution 1 98100 98000 (address 2) (address 8)
    (by decide) rfl s h.pc
  simp only [h.row,h.count,if_pos hi] at heGuard
  have heRow:=row_execution {s2 with pc:=0} rfl h.one
  have heCall : execute vandermondeProgram 4 s2=some mid :=
    execute_call 2 3 rowSetup (by decide) rfl s2 (rowState s) rfl 3 heRow.1 heRow.2
  refine ⟨mid,NLAScalarTrialSelector.execute_trans vandermondeProgram 1 4 s s2 mid heGuard heCall,?_⟩
  refine ⟨(row_parameters h.toParameters).call_transfer 2 3,rfl,?_,?_,?_,?_,h.memory⟩
  · change (rowState s).indices 98100=i
    simpa [rowState] using h.row
  · change (rowState s).indices 98101=0
    simp [rowState]
  · change (rowState s).indices 1120=n-1-i
    simp [rowState,h.count,h.row]
  · intro t ht
    change word s.memory output t=_
    exact h.words t (by omega)

theorem inner_loop (n nodes output i : ℕ) (initial : MachineState)
    (hi : i < n) (hspan : nodes+2*n ≤ output) :
    ∀ remaining j (s : MachineState),j+remaining=n →
      Invariant n nodes output i j initial s →
      ∃ ticks final,execute vandermondeProgram ticks s=some final ∧ final.pc=address 7 ∧
        Invariant n nodes output i n initial {final with pc:=address 3} ∧
        ticks ≤ (22*n+29)*remaining+1 := by
  intro remaining
  induction remaining with
  | zero =>
    intro j s hsum h
    have hj : j=n := by omega
    have he:=guard_execution 3 98101 98000 (address 4) (address 7)
      (by decide) rfl s h.pc
    have hg : ¬s.indices 98101 < s.indices 98000 := by rw [h.column,h.count];omega
    simp only [if_neg hg] at he
    refine ⟨1,{s with pc:=address 7},he,rfl,?_,by omega⟩
    simpa only [hj] using h.pc_reset
  | succ remaining ih =>
    intro j s hsum h
    obtain ⟨t,mid,he,hn,hclock⟩:=entry_correct n nodes output i j initial s h hi (by omega) hspan
    obtain ⟨tt,final,hr,hpc,hfinal,hbound⟩:=ih (j+1) mid (by omega) hn
    refine ⟨t+tt,final,NLAScalarTrialSelector.execute_trans vandermondeProgram _ _ s mid final he hr,
      hpc,hfinal,?_⟩
    nlinarith

theorem row_advance (n nodes output i : ℕ) (initial s : MachineState)
    (h : Invariant n nodes output i n initial {s with pc:=address 3})
    (hp : s.pc=address 7) :
    ∃ final,execute vandermondeProgram 2 s=some final ∧
      OuterInvariant n nodes output (i+1) initial final := by
  let final : MachineState:=callResult 7 1 (advanced s)
  have heRaw:=advance_execution {s with pc:=0} rfl h.one
  have he : execute vandermondeProgram 2 s=some final :=
    execute_call 7 1 advance (by decide) rfl s (advanced s) hp 1 heRaw.1 heRaw.2
  refine ⟨final,he,⟨(advance_parameters h.toParameters).call_transfer 7 1,rfl,?_,?_,h.memory⟩⟩
  · change (advanced s).indices 98100=i+1
    have hrow : s.indices 98100=i := h.row
    simp [advanced,hrow]
  · intro t ht
    exact h.words t (by nlinarith)

theorem outer_loop (n nodes output : ℕ) (initial : MachineState)
    (hspan : nodes+2*n ≤ output) :
    ∀ remaining i (s : MachineState),i+remaining=n →
      OuterInvariant n nodes output i initial s →
      ∃ ticks final,execute vandermondeProgram ticks s=some final ∧
        Halted vandermondeProgram final ∧ final.pc=address 8 ∧
        OuterInvariant n nodes output n initial {final with pc:=address 1} ∧
        ticks ≤ ((22*n+29)*n+8)*remaining+1 := by
  intro remaining
  induction remaining with
  | zero =>
    intro i s hsum h
    have hi : i=n := by omega
    have he:=guard_execution 1 98100 98000 (address 2) (address 8)
      (by decide) rfl s h.pc
    have hg : ¬s.indices 98100 < s.indices 98000 := by rw [h.row,h.count];omega
    simp only [if_neg hg] at he
    refine ⟨1,{s with pc:=address 8},he,program_halted _ rfl,rfl,?_,by omega⟩
    simpa only [hi] using h.pc_reset
  | succ remaining ih =>
    intro i s hsum h
    have hi : i < n := by omega
    obtain ⟨sInner,heStart,hInner⟩:=row_start n nodes output i initial s h hi
    obtain ⟨it,sAdvance,heInner,hpc,hInnerFinal,hInnerClock⟩:=
      inner_loop n nodes output i initial hi hspan n 0 sInner (by omega) hInner
    obtain ⟨next,heAdvance,hNext⟩:=row_advance n nodes output i initial sAdvance hInnerFinal hpc
    obtain ⟨rest,final,heRest,hh,hfinalpc,hfinal,hRestClock⟩:=ih (i+1) next (by omega) hNext
    have he1:=NLAScalarTrialSelector.execute_trans vandermondeProgram 5 it s sInner sAdvance heStart heInner
    have he2:=NLAScalarTrialSelector.execute_trans vandermondeProgram _ 2 s sAdvance next he1 heAdvance
    have heAll:=NLAScalarTrialSelector.execute_trans vandermondeProgram _ rest s next final he2 heRest
    refine ⟨5+it+2+rest,final,heAll,hh,hfinalpc,hfinal,?_⟩
    nlinarith

end NLASeedDescendingVandermondeLoop
end
