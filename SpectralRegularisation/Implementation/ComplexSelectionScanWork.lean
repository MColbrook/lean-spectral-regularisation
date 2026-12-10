module

public import SpectralRegularisation.Implementation.ComplexSelectionStateWork
public import SpectralRegularisation.Implementation.ComplexSelectionMathWork

@[expose] public section

/-! Full bounded execution of the actual comparison scan. The invariant is
proved from the executed updates; no candidate index or trace is an input. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexSelectionScan
open DeterministicSpectralRegularisation NLAComplexSelectionProgram
  NLAComplexSelectionMemory NLAComplexSelectionState NLAComplexSelectionMath

structure Invariant (initial s : MachineState) (k r : ℕ) : Prop where
  pc : s.pc=10
  count : s.indices 96000=initial.indices 96000
  base : s.indices 96002=initial.indices 96002
  outer : s.indices 97100=k
  counter : s.indices 97101=k+r+1
  minimum : s.indices 97102=minimumIndex (word initial.memory (initial.indices 96002)) k r
  best : s.registers 180=
    (word initial.memory (initial.indices 96002)
      (minimumIndex (word initial.memory (initial.indices 96002)) k r)).re
  pointer : s.indices 97103=initial.indices 96002+2*k
  zero : s.indices 97190=0
  one : s.indices 97191=1
  two : s.indices 97192=2
  memory : s.memory=initial.memory
  index_frame : IndexFrame initial s
  real_frame : RealFrame initial s

theorem Invariant.pc_reset {initial s : MachineState} {k r : ℕ}
    (h : Invariant initial s k r) :
    Invariant initial {s with pc:=10} k r := by
  exact ⟨rfl,h.count,h.base,h.outer,h.counter,h.minimum,h.best,h.pointer,
    h.zero,h.one,h.two,h.memory,h.index_frame,h.real_frame⟩

theorem initial_invariant (s : MachineState)
    (hz : s.indices 97190=0) (ho : s.indices 97191=1) (ht : s.indices 97192=2) :
    Invariant s (prepared s) (s.indices 97100) 0 := by
  obtain ⟨hp,hi,hj,hm,hip,hbest,hmem,hz',ho',ht'⟩:=prepared_values s
  refine ⟨hp,(prepared_frames s).1 _ (by omega),(prepared_frames s).1 _ (by omega),
    hi,?_,?_,?_,hip,hz'.trans hz,ho'.trans ho,ht'.trans ht,hmem,
    (prepared_frames s).1,(prepared_frames s).2⟩
  · simpa using hj
  · simpa only [minimumIndex] using hm
  · simpa only [minimumIndex] using hbest

theorem next_invariant {initial s : MachineState} {k r : ℕ}
    (h : Invariant initial s k r) : Invariant initial (scanBody s) k (r+1) := by
  obtain ⟨hp,hi,hj,hm,hb,hip,hmem,hz,ho,ht⟩:=scanBody_values s
  have hc : candidate s=(word initial.memory (initial.indices 96002) (k+r+1)).re := by
    simp only [candidate,h.base,h.counter,h.memory,word]
  refine ⟨hp,((scanBody_frames s).1 _ (by omega)).trans h.count,
    ((scanBody_frames s).1 _ (by omega)).trans h.base,hi.trans h.outer,?_,?_,?_,
    hip.trans h.pointer,hz.trans h.zero,ho.trans h.one,ht.trans h.two,
    hmem.trans h.memory,h.index_frame.trans (scanBody_frames s).1,
    h.real_frame.trans (scanBody_frames s).2⟩
  · rw [hj,h.counter]
    omega
  · rw [hm,hc,h.best,h.counter,h.minimum]
    rfl
  · rw [hb,hc,h.best]
    simp only [minimumIndex]
    split_ifs <;> rfl

theorem scan_loop (initial : MachineState) (k : ℕ) :
    ∀ remaining r (s : MachineState),
      k+r+1+remaining=initial.indices 96000 →
      Invariant initial s k r →
      ∃ ticks final,execute sortProgram ticks s=some final ∧ final.pc=18 ∧
        Invariant initial {final with pc:=10} k (r+remaining) ∧ ticks≤8*remaining+1 := by
  intro remaining
  induction remaining with
  | zero =>
    intro r s hsum h
    have hg : ¬s.indices 97101<s.indices 96000 := by rw [h.counter,h.count];omega
    refine ⟨1,{s with pc:=18},scan_finish_execute s h.pc hg,rfl,?_,by omega⟩
    simpa only [Nat.add_zero] using h.pc_reset
  | succ remaining ih =>
    intro r s hsum h
    have hg : s.indices 97101<s.indices 96000 := by rw [h.counter,h.count];omega
    have he:=scan_execute s h.pc h.zero h.one h.two hg
    have hn:=next_invariant h
    obtain ⟨ticks,final,hr,hpc,hfinal,hclock⟩:=
      ih (r+1) (scanBody s) (by omega) hn
    refine ⟨scanCost s+ticks,final,?_,hpc,?_,?_⟩
    · exact NLAScalarTrialSelector.execute_trans sortProgram _ _ s (scanBody s) final he hr
    · convert hfinal using 1 <;> omega
    · have hc:=scanCost_le s
      omega

end NLAComplexSelectionScan
end
