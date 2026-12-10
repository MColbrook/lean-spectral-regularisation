module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorZeroSetupWork

@[expose] public section

/-! Complete actual thin-factor arena initializer. The saved words,
concrete pointer formulas, zero counters and every zero arena word are
constructed by the65+43+3 setters and the ordinary MemoryZero stores. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorInitializationExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLALocalIterationLowNumeratorInitializationProgram NLALocalIterationLowNumeratorInitializationData
open NLALocalIterationLowNumeratorSave NLALocalIterationLowNumeratorLayoutValues
open NLALocalIterationLowNumeratorZeroSetup NLALocalIterationLowNumeratorLayoutMetadata

theorem saved_output_pc {initial final : MachineState} (h : Saved initial final) (pc : ℕ) :
    Saved initial {final with pc:=pc} := by exact {h with}

theorem counters_output_pc {j q : ℕ} {final : MachineState} (h : Counters j q final) (pc : ℕ) :
    Counters j q {final with pc:=pc} := ⟨h.column,h.active⟩

theorem layout_output_pc {d r F : ℕ} {final : MachineState} (h : Layout d r F final) (pc : ℕ) :
    Layout d r F {final with pc:=pc} := by exact {h with}
theorem initialized_output_pc {initial final : MachineState} (h : Initialized initial final) (pc : ℕ) :
    Initialized initial {final with pc:=pc} := by
  refine ⟨?_,?_,?_,h.zero,h.memory,h.indices,h.registers⟩
  · exact {h.saved with}
  · exact {h.layout with}
  · exact {h.counters with}

theorem initializeProgram_correct (initial : MachineState) (hpc : initial.pc=0) :
    ∃ ticks final,execute initializeProgram ticks initial=some final ∧ Halted initializeProgram final ∧
      ticks <= clock (initial.indices 0) (initial.indices 1) ∧ Initialized initial final := by
  let a:=run saveAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct saveAssignments {initial with pc:=0} rfl
  have ha : Saved initial a := by
    have h:=save_saved {initial with pc:=0}
    exact {h with}
  have hca : Counters 0 0 a:=save_counters {initial with pc:=0}
  have ha0 : Saved initial {a with pc:=0}:=saved_output_pc ha 0
  have hca0 : Counters 0 0 {a with pc:=0}:=counters_output_pc hca 0
  let b:=run layoutAssignments {a with pc:=0}
  obtain ⟨heB,hhB,_⟩:=program_correct layoutAssignments {a with pc:=0} rfl
  have hb : Saved initial b:=layout_saved ha0
  have hlb : Layout (initial.indices 0) (initial.indices 1) (initial.indices 31) b:=layout_values ha0
  have hcb : Counters 0 0 b:=layout_counters hca0
  have hb0 : Saved initial {b with pc:=0}:=saved_output_pc hb 0
  have hlb0 : Layout (initial.indices 0) (initial.indices 1) (initial.indices 31) {b with pc:=0}:=layout_output_pc hlb 0
  have hcb0 : Counters 0 0 {b with pc:=0}:=counters_output_pc hcb 0
  let c:=run zeroAssignments {b with pc:=0}
  obtain ⟨heC,hhC,_⟩:=program_correct zeroAssignments {b with pc:=0} rfl
  have hc : Saved initial c:=zero_saved hb0
  have hlc : Layout (initial.indices 0) (initial.indices 1) (initial.indices 31) c:=zero_layout hlb0
  have hcc : Counters 0 0 c:=zero_counters hcb0
  obtain ⟨hN,hF,_⟩:=zero_values hb0 hlb0
  let N:=arenaWords (initial.indices 0) (initial.indices 1)
  let F:=initial.indices 31
  obtain ⟨tz,z,heZ,hhZ,_,htZ,hz,hmZ,_,_,hiZ,hrZ⟩:=NLAMemoryZero.zeroProgram_correct N F
    {c with pc:=0} rfl hN hF
  have hSavedZ : Saved initial z:=NLALocalIterationLowNumeratorSave.Saved.transfer hc
    (fun i hi=>hiZ i (by have h:=savedIndex_high i hi;omega))
  have hLayoutZ : Layout (initial.indices 0) (initial.indices 1) (initial.indices 31) z :=
    NLALocalIterationLowNumeratorLayoutMetadata.Layout.transfer hlc
      (fun i hi=>hiZ i (by have h:=layoutIndex_high i hi;omega))
  have hCountersZ : Counters 0 0 z:=NLALocalIterationLowNumeratorSave.Counters.transfer hcc
    (fun i hi=>hiZ i (by rcases hi with rfl|rfl <;> decide))
  have hmC : c.memory=initial.memory :=
    (run_memory zeroAssignments {b with pc:=0}).trans
      ((run_memory layoutAssignments {a with pc:=0}).trans (run_memory saveAssignments {initial with pc:=0}))
  have hResult : Initialized initial z := by
    refine ⟨hSavedZ,hLayoutZ,hCountersZ,?_,?_,?_,?_⟩
    · intro x hxlo hxhi
      have hIndex : x-F < N:=by change F <= x at hxlo;change x < F+N at hxhi;omega
      have hAdd : F+(x-F)=x:=by change F <= x at hxlo;omega
      have h:=hz (x-F) hIndex
      simpa only [hAdd] using h
    · intro x hx
      exact (hmZ x hx).trans (congrFun hmC x)
    · intro i hi ho
      exact (hiZ i (by omega)).trans
        ((zero_high {b with pc:=0} i hi).trans
        ((layout_indices {a with pc:=0} i hi ho).trans (save_indices {initial with pc:=0} i hi ho)))
    · intro i hi
      exact (hrZ i (by omega)).trans
        ((congrFun (run_reals zeroAssignments {b with pc:=0}) i).trans
        ((congrFun (run_reals layoutAssignments {a with pc:=0}) i).trans
        (congrFun (run_reals saveAssignments {initial with pc:=0}) i)))
  let ticks:=65+1+(43+1+(3+1+(tz+1+0)))
  have hTrace : ChainExecution sources initial ticks z:=
    .cons _ _ initial a z 65 _ heA hhA
      (.cons _ _ a b z 43 _ heB hhB
      (.cons _ _ b c z 3 _ heC hhC (.cons _ [] c z z tz 0 heZ hhZ (.nil z))))
  refine ⟨ticks,{z with pc:=size},chain_executes initial z ticks hpc hTrace,
    initialize_halted _ rfl,?_,initialized_output_pc hResult size⟩
  dsimp [ticks,clock]
  change tz <= 4*arenaWords (initial.indices 0) (initial.indices 1)+5 at htZ
  omega

end NLALocalIterationLowNumeratorInitializationExecution
end
