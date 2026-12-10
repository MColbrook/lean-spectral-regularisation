module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorPointCacheStepsWork

@[expose] public section

/-! One actual ordinary-loop iteration. Equality skips the self index;
every other node executes the distance/minimum kernels and increments
the counter. All branch and return-transfer steps are charged. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorPointCell
open DeterministicSpectralRegularisation NLAIndividualReferenceSelector
  NLAIndividualReferenceSelectorPointProgram NLAIndividualReferenceSelectorPointAux
  NLAIndividualReferenceSelectorPointCache NLAIndividualReferenceSelectorPointCacheSteps

theorem route_different (s : MachineState) (hp : s.pc=address 4)
    (hne : s.indices 114110≠s.indices 114106) :
    ∃ ticks,ticks ≤ 2 ∧ execute pointProgram ticks s=some {s with pc:=address 6} := by
  by_cases h : s.indices 114110<s.indices 114106
  · refine ⟨1,by omega,?_⟩
    simpa only [if_pos h] using lower_execute s hp
  · have hGt : s.indices 114106<s.indices 114110 := by omega
    have he1 : execute pointProgram 1 s=some {s with pc:=address 5} := by
      simpa only [if_neg h] using lower_execute s hp
    have he2 : execute pointProgram 1 {s with pc:=address 5}=some {s with pc:=address 6} := by
      simpa only [if_pos hGt] using upper_execute {s with pc:=address 5} rfl
    refine ⟨2,by omega,?_⟩
    rw [show (2:ℕ)=1+1 by decide,execute_add,he1,Option.bind_some]
    exact he2

theorem skip_step (initial s : MachineState) (j : ℕ) (hp : s.pc=address 3)
    (h : Cache initial j s) (hj : j < initial.indices 114100) (heq : j=initial.indices 114106) :
    ∃ after,execute pointProgram 5 s=some after ∧ after.pc=address 3 ∧ Cache initial (j+1) after := by
  have hn:=h.metadata 114100 (by unfold StableIndex;decide)
  have hi:=h.metadata 114106 (by unfold StableIndex;decide)
  have hGuard : s.indices 114110<s.indices 114100 := by rw [h.counter,hn];exact hj
  have hLow : ¬s.indices 114110<s.indices 114106 := by rw [h.counter,hi];omega
  have hHigh : ¬s.indices 114106<s.indices 114110 := by rw [h.counter,hi];omega
  have e1 : execute pointProgram 1 s=some {s with pc:=address 4} := by
    simpa only [if_pos hGuard] using guard_execute s hp
  have e2 : execute pointProgram 1 {s with pc:=address 4}=some {s with pc:=address 5} := by
    simpa only [if_neg hLow] using lower_execute {s with pc:=address 4} rfl
  have e3 : execute pointProgram 1 {s with pc:=address 5}=some {s with pc:=address 8} := by
    simpa only [if_neg hHigh] using upper_execute {s with pc:=address 5} rfl
  let after:=callResult 3 (advanced {s with pc:=0})
  have e4 : execute pointProgram 2 {s with pc:=address 8}=some after :=
    execute_call 8 3 advanceProgram (by decide) rfl _ _ rfl 1
      (advance_correct {s with pc:=0} rfl h.one) (advance_halted _)
  refine ⟨after,?_,rfl,?_⟩
  · rw [show (5:ℕ)=1+(1+(1+2)) by decide,execute_add,e1,Option.bind_some,
      execute_add,e2,Option.bind_some,execute_add,e3,Option.bind_some]
    exact e4
  · exact (cache_after_skip (h.pc_transfer 0) heq).pc_transfer (address 3)

theorem different_step (initial s : MachineState) (j : ℕ) (hp : s.pc=address 3)
    (h : Cache initial j s) (hj : j < initial.indices 114100) (hne : j≠initial.indices 114106) :
    ∃ ticks after,execute pointProgram ticks s=some after ∧ ticks ≤ 19 ∧
      after.pc=address 3 ∧ Cache initial (j+1) after := by
  have hn:=h.metadata 114100 (by unfold StableIndex;decide)
  have hi:=h.metadata 114106 (by unfold StableIndex;decide)
  have hGuard : s.indices 114110<s.indices 114100 := by rw [h.counter,hn];exact hj
  have hDifferent : s.indices 114110≠s.indices 114106 := by rw [h.counter,hi];exact hne
  have e1 : execute pointProgram 1 s=some {s with pc:=address 4} := by
    simpa only [if_pos hGuard] using guard_execute s hp
  obtain ⟨r,hr,eRoute⟩:=route_different {s with pc:=address 4} rfl hDifferent
  let dist:=callResult 7 (NLAIndividualReferenceSelectorDistance.finished {s with pc:=0})
  have eDist : execute pointProgram 11 {s with pc:=address 6}=some dist :=
    execute_call 6 7 NLAIndividualReferenceSelectorDistance.distanceProgram (by decide) rfl _ _ rfl 10
      (NLAIndividualReferenceSelectorDistance.program_correct {s with pc:=0} rfl h.one h.two)
      (NLAIndividualReferenceSelectorDistance.program_halted _)
  have hDist : Cache initial j dist := ((h.pc_transfer 0).after_distance).pc_transfer (address 7)
  have hValue : dist.registers 9=distanceSq initial.memory (initial.indices 114101) (initial.indices 114106) j :=
    (NLAIndividualReferenceSelectorDistance.finished_value {s with pc:=0}).trans (h.pc_transfer 0).distance_value
  obtain ⟨m,hm,eMin⟩:=min_correct {dist with pc:=0} rfl
  let low:=callResult 8 (minimized {dist with pc:=0})
  have eMinCall : execute pointProgram (m+1) dist=some low :=
    execute_call 7 8 minProgram (by decide) rfl _ _ rfl m eMin (min_halted _)
  let after:=callResult 3 (advanced {low with pc:=0})
  have hOne : low.indices 114131=1 := hDist.one
  have eAdvance : execute pointProgram 2 low=some after :=
    execute_call 8 3 advanceProgram (by decide) rfl _ _ rfl 1
      (advance_correct {low with pc:=0} rfl hOne) (advance_halted _)
  refine ⟨1+(r+(11+((m+1)+2))),after,?_,by omega,rfl,?_⟩
  · rw [execute_add,e1,Option.bind_some,execute_add,eRoute,Option.bind_some,
      execute_add,eDist,Option.bind_some,execute_add,eMinCall,Option.bind_some]
    exact eAdvance
  · exact (cache_after_minimum (hDist.pc_transfer 0) hne hValue).pc_transfer (address 3)

theorem cell_correct (initial s : MachineState) (j : ℕ) (hp : s.pc=address 3)
    (h : Cache initial j s) (hj : j < initial.indices 114100) :
    ∃ ticks after,execute pointProgram ticks s=some after ∧ ticks ≤ 19 ∧
      after.pc=address 3 ∧ Cache initial (j+1) after := by
  by_cases heq : j=initial.indices 114106
  · obtain ⟨after,he,hp,hc⟩:=skip_step initial s j hp h hj heq
    exact ⟨5,after,he,by decide,hp,hc⟩
  · exact different_step initial s j hp h hj heq

end NLAIndividualReferenceSelectorPointCell
end
