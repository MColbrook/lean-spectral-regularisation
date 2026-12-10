module

public import SpectralRegularisation.Implementation.ComplexSelectionScanWork

@[expose] public section

/-! One outer selection step and the complete charged quadratic execution. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexSelectionExecution
open DeterministicSpectralRegularisation NLAComplexSelectionProgram
  NLAComplexSelectionMemory NLAComplexSelectionState NLAComplexSelectionMath

structure OuterInvariant (initial s : MachineState) (k : ℕ) : Prop where
  pc : s.pc=4
  count : s.indices 96000=initial.indices 96000
  base : s.indices 96002=initial.indices 96002
  outer : s.indices 97100=k
  zero : s.indices 97190=0
  one : s.indices 97191=1
  two : s.indices 97192=2
  words : ∀ j,word s.memory (initial.indices 96002) j=
    selection (word initial.memory (initial.indices 96002)) (initial.indices 96000) k j
  memory_frame : ∀ x,x < initial.indices 96002 ∨
    initial.indices 96002+2*initial.indices 96000 ≤ x → s.memory x=initial.memory x
  index_frame : IndexFrame initial s
  real_frame : RealFrame initial s

theorem OuterInvariant.pc_reset {initial s : MachineState} {k : ℕ}
    (h : OuterInvariant initial s k) : OuterInvariant initial {s with pc:=4} k := by
  exact ⟨rfl,h.count,h.base,h.outer,h.zero,h.one,h.two,h.words,h.memory_frame,h.index_frame,h.real_frame⟩

theorem initial_invariant (initial : MachineState) :
    OuterInvariant initial (ready initial) 0 := by
  obtain ⟨hp,hi,hz,ho,ht,hm⟩:=ready_values initial
  refine ⟨hp,(ready_frames initial).1 _ (by omega),(ready_frames initial).1 _ (by omega),
    hi,hz,ho,ht,?_,?_,(ready_frames initial).1,(ready_frames initial).2⟩
  · intro j
    rw [hm]
    rfl
  · intro x hx
    exact congrFun hm x

theorem outer_step {initial s : MachineState} {k : ℕ}
    (h : OuterInvariant initial s k) (hk : k < initial.indices 96000) :
    ∃ ticks final,execute sortProgram ticks s=some final ∧
      OuterInvariant initial final (k+1) ∧ ticks ≤ 8*initial.indices 96000+20 := by
  have hg : s.indices 97100 < s.indices 96000 := by rw [h.outer,h.count];exact hk
  have hp:=prepare_execute s h.pc h.zero h.one h.two hg
  have hscan0 : NLAComplexSelectionScan.Invariant s (prepared s) k 0 := by
    simpa only [h.outer] using NLAComplexSelectionScan.initial_invariant s h.zero h.one h.two
  obtain ⟨ticks,scanned,he,hpc,hscanRaw,hclock⟩:=
    NLAComplexSelectionScan.scan_loop s k (s.indices 96000-k-1) 0 (prepared s) (by rw [h.count];omega) hscan0
  have hs : NLAComplexSelectionScan.Invariant s {scanned with pc:=10} k (s.indices 96000-k-1) := by
    simpa only [Nat.zero_add] using hscanRaw
  have hptr : scanned.indices 97103=scanned.indices 96002+2*scanned.indices 97100 := by
    rw [hs.pointer,hs.base,hs.outer]
  have heSwap:=swap_execute scanned hpc hs.one hs.two
  have hm : (swapped scanned).memory=
      swapMemory s.memory (s.indices 96002) k
        (minimumIndex (word s.memory (s.indices 96002)) k (s.indices 96000-k-1)) := by
    rw [swapped_memory scanned hptr,hs.memory,hs.base,hs.outer,hs.minimum]
  have hv:=swapped_values scanned
  have hiFrame : IndexFrame s (swapped scanned) :=
    hs.index_frame.trans (swapped_frames scanned).1
  have hrFrame : RealFrame s (swapped scanned) :=
    hs.real_frame.trans (swapped_frames scanned).2
  refine ⟨6+ticks+13,swapped scanned,?_,?_,?_⟩
  · have hfirst:=NLAScalarTrialSelector.execute_trans sortProgram 6 ticks s (prepared s) scanned hp he
    exact NLAScalarTrialSelector.execute_trans sortProgram _ 13 s scanned (swapped scanned) hfirst heSwap
  · refine ⟨hv.1,(hiFrame _ (by omega)).trans h.count,(hiFrame _ (by omega)).trans h.base,
      hv.2.1.trans (congrArg (·+1) hs.outer),hv.2.2.1.trans hs.zero,
      hv.2.2.2.1.trans hs.one,hv.2.2.2.2.trans hs.two,?_,?_,
      h.index_frame.trans hiFrame,h.real_frame.trans hrFrame⟩
    · intro j
      rw [hm,h.base,swapMemory_word]
      have hw : word s.memory (initial.indices 96002)=
          selection (word initial.memory (initial.indices 96002)) (initial.indices 96000) k :=
        funext h.words
      change swapValues (word s.memory (initial.indices 96002)) k
        (minimumIndex (word s.memory (initial.indices 96002)) k (s.indices 96000-k-1)) j=_
      rw [hw,h.count]
      rfl
    · intro x hx
      rw [hm,h.base,h.count]
      have hmb:=minimumIndex_bounds (word s.memory (initial.indices 96002)) k
        (initial.indices 96000-k-1)
      exact (swapMemory_outside s.memory (initial.indices 96002) (initial.indices 96000)
        k _ x hk (by omega) hx).trans (h.memory_frame x hx)
  · rw [h.count] at hclock
    omega

theorem sort_loop (initial : MachineState) :
    ∀ remaining k (s : MachineState),k+remaining=initial.indices 96000 →
      OuterInvariant initial s k →
      ∃ ticks final,execute sortProgram ticks s=some final ∧ Halted sortProgram final ∧
        final.pc=31 ∧ OuterInvariant initial {final with pc:=4} (initial.indices 96000) ∧
        ticks ≤ (8*initial.indices 96000+20)*remaining+1 := by
  intro remaining
  induction remaining with
  | zero =>
    intro k s hsum h
    have hk : k=initial.indices 96000 := by omega
    have hg : ¬s.indices 97100 < s.indices 96000 := by rw [h.outer,h.count];omega
    refine ⟨1,{s with pc:=31},finish_execute s h.pc hg,sort_halted _ rfl,rfl,?_,by omega⟩
    simpa only [hk] using h.pc_reset
  | succ remaining ih =>
    intro k s hsum h
    obtain ⟨t,mid,he,hn,hclock⟩:=outer_step h (by omega)
    obtain ⟨tt,final,hr,hh,hp,hfinal,hbound⟩:=ih (k+1) mid (by omega) hn
    refine ⟨t+tt,final,NLAScalarTrialSelector.execute_trans sortProgram _ _ s mid final he hr,
      hh,hp,hfinal,?_⟩
    nlinarith

structure Result (initial final : MachineState) : Prop where
  words : ∀ j,word final.memory (initial.indices 96002) j=
    selection (word initial.memory (initial.indices 96002)) (initial.indices 96000)
      (initial.indices 96000) j
  permutation : ∃ σ : Equiv.Perm (Fin (initial.indices 96000)),
    ∀ j : Fin (initial.indices 96000),
      word final.memory (initial.indices 96002) j=
        word initial.memory (initial.indices 96002) (σ j)
  ordered : Monotone (fun j : Fin (initial.indices 96000)=>
    (word final.memory (initial.indices 96002) j).re)
  memory_frame : ∀ x,x < initial.indices 96002 ∨
    initial.indices 96002+2*initial.indices 96000 ≤ x → final.memory x=initial.memory x
  index_frame : IndexFrame initial final
  real_frame : RealFrame initial final

theorem sortProgram_correct (initial : MachineState) (hp : initial.pc=0) :
    ∃ ticks final,execute sortProgram ticks initial=some final ∧ Halted sortProgram final ∧
      final.pc=31 ∧ ticks ≤ (8*initial.indices 96000+20)*initial.indices 96000+5 ∧
      Result initial final := by
  have he:=setup_execute initial hp
  obtain ⟨ticks,final,hr,hh,hpc,hfinal,hclock⟩:=
    sort_loop initial (initial.indices 96000) 0 (ready initial) (by omega) (initial_invariant initial)
  refine ⟨4+ticks,final,NLAScalarTrialSelector.execute_trans sortProgram _ _ initial (ready initial) final he hr,
    hh,hpc,by omega,?_⟩
  refine ⟨hfinal.words,?_,?_,hfinal.memory_frame,hfinal.index_frame,hfinal.real_frame⟩
  · obtain ⟨σ,hσ⟩:=selection_finite_permutation (word initial.memory (initial.indices 96002))
      (initial.indices 96000) (initial.indices 96000) le_rfl
    exact ⟨σ,fun j=>(hfinal.words j).trans (hσ j)⟩
  · intro i j hij
    change (word final.memory (initial.indices 96002) i).re≤
      (word final.memory (initial.indices 96002) j).re
    have hwi : word final.memory (initial.indices 96002) i=
        selection (word initial.memory (initial.indices 96002)) (initial.indices 96000)
          (initial.indices 96000) i := hfinal.words i
    have hwj : word final.memory (initial.indices 96002) j=
        selection (word initial.memory (initial.indices 96002)) (initial.indices 96000)
          (initial.indices 96000) j := hfinal.words j
    rw [hwi,hwj]
    exact selection_monotone (word initial.memory (initial.indices 96002)) (initial.indices 96000) hij

end NLAComplexSelectionExecution
end
