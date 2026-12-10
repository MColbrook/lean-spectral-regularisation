module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorWeightLoopWork

@[expose] public section

/-! Whole exact weight/sum/least-max/priority-decision execution. The
stable physical boundary is constructed by the front/power join. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorWeightRoot
open DeterministicSpectralRegularisation NLAIndividualReferenceSelector
  NLAIndividualReferenceSelectorWeightProgram NLAIndividualReferenceSelectorWeightData
  NLAIndividualReferenceSelectorWeightCacheSteps NLAIndividualReferenceSelectorWeightControl

structure Result (initial final : MachineState) : Prop where
  cache : Cache initial (initial.indices 0) final
  decision : final.indices 114016=(if badCount initial ≤ initial.indices 114004 then 0
    else if initial.indices 0 ≤ totalWeight initial then 1 else 2)

theorem cache_decided {initial s : MachineState} {j : ℕ} (h : Cache initial j s) :
    Cache initial j (decided s) := by
  refine {h with
    stable:=stable_index_frame h.stable rfl rfl ?_
    counter:=by simpa [decided] using h.counter
    total:=by simpa [decided] using h.total
    best:=by simpa [decided] using h.best
    one:=by simpa [decided] using h.one
    zero:=by simpa [decided] using h.zero}
  intro i hi
  exact decision_indices s i hi.2.2.1

theorem decision_value {initial s : MachineState} (h : Cache initial (initial.indices 0) s) :
    decisionValue s=(if badCount initial ≤ initial.indices 114004 then 0
      else if initial.indices 0 ≤ totalWeight initial then 1 else 2) := by
  have hm:=h.stable.metadata 114004 (by unfold PublicIndex;decide)
  rw [decisionValue,h.stable.bad,hm,h.stable.dimension,h.total]
  rfl

theorem program_correct (initial start : MachineState) (hp : start.pc=0)
    (hn : 2 ≤ initial.indices 0) (hStable : Stable initial start) :
    ∃ ticks final,execute weightProgram ticks start=some final ∧ Halted weightProgram final ∧
      final.pc=address 5 ∧ ticks ≤ 100*(initial.indices 0+1)*(depth initial+1) ∧ Result initial final := by
  let first:=callResult 1 (initialized {start with pc:=0})
  have hHead:=header_correct {start with pc:=0} rfl
  have heP : execute weightProgram 7 start=some first :=
    execute_call 0 1 headerProgram (by decide) rfl start _
      (by simpa only [address_zero] using hp) 6 hHead.1 hHead.2
  have hFirst : Cache initial 0 first:=cache_pc_transfer
    (initialized_cache (stable_pc_transfer hStable 0)) (address 1)
  obtain ⟨t,middle,heL,ht,hpc,h⟩:=NLAIndividualReferenceSelectorWeightLoop.iterate initial hn
    (initial.indices 0) 0 first (by omega) rfl hFirst
  obtain ⟨d,hd,heD,hhD⟩:=decision_correct {middle with pc:=0} rfl
  let final:=callResult 5 (decided {middle with pc:=0})
  have heF : execute weightProgram (d+1) middle=some final :=
    execute_call 4 5 decisionProgram (by decide) rfl middle _ hpc d heD hhD
  refine ⟨7+(t+(d+1)),final,?_,program_halted final rfl,rfl,?_,?_⟩
  · rw [execute_add,heP,Option.bind_some,execute_add,heL,Option.bind_some]
    exact heF
  · nlinarith only [ht,hd,Nat.zero_le (depth initial*initial.indices 0)]
  · refine ⟨cache_pc_transfer (cache_decided (cache_pc_transfer h 0)) (address 5),?_⟩
    change Function.update middle.indices 114016 (decisionValue {middle with pc:=0}) 114016=_
    simpa only [Function.update_self] using decision_value (cache_pc_transfer h 0)

end NLAIndividualReferenceSelectorWeightRoot
end
