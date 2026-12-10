module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorFrontLoopWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorFrontPrefixWork

@[expose] public section

/-! Whole raw all-point reference-gap/score producer, retaining exact strict
count and ratio maximum. Its genuinely quadratic clock is explicit. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorFrontRoot
open DeterministicSpectralRegularisation NLAIndividualReferenceSelectorFrontProgram
  NLAIndividualReferenceSelectorFrontData NLAIndividualReferenceSelectorFrontPrefix

structure Result (initial final : MachineState) : Prop where
  cache : Cache initial (initial.indices 0) final
  frontier : final.indices 31=initial.indices 31+4*initial.indices 0

theorem cache_frontier {initial s : MachineState} {j : ℕ} (h : Cache initial j s) (F : ℕ) :
    Cache initial j {s with indices:=Function.update s.indices 31 F} := by
  refine {h with
    zero:=by simpa using h.zero
    one:=by simpa using h.one
    two:=by simpa using h.two
    count:=by simpa using h.count
    nodes:=by simpa using h.nodes
    alpha:=by simpa using h.alpha
    beta:=by simpa using h.beta
    gap:=by simpa using h.gap
    score:=by simpa using h.score
    source_frontier:=by simpa using h.source_frontier
    output_end:=by simpa using h.output_end
    gap_public:=by simpa using h.gap_public
    score_public:=by simpa using h.score_public
    weights_public:=by simpa using h.weights_public
    counter:=by simpa using h.counter
    bad_count:=by simpa using h.bad_count
    metadata:=?_}
  intro i hi
  simpa only [Function.update_of_ne hi.1] using h.metadata i hi

theorem program_correct (initial : MachineState) (hp : initial.pc=0)
    (hn : 2 ≤ initial.indices 0) (hb : SourcesBefore initial) :
    ∃ ticks final,execute frontProgram ticks initial=some final ∧ Halted frontProgram final ∧
      final.pc=address 6 ∧ ticks ≤ 200*(initial.indices 0+1)^2 ∧ Result initial final := by
  have heP:=prefix_execute initial hp hn
  obtain ⟨t,middle,heL,ht,hpc,h⟩:=NLAIndividualReferenceSelectorFrontLoop.iterate initial hn hb
    (initial.indices 0) 0 (prefixState initial) (by omega) (prefix_pc initial) (prefix_cache initial)
  let stopped : MachineState := {middle with pc:=1,indices:=Function.update middle.indices 31 (middle.indices 114108)}
  let final:=callResult 6 stopped
  have heF:=finish_correct {middle with pc:=0} rfl h.zero
  have heT : execute frontProgram 2 middle=some final :=
    execute_call 5 6 finishProgram (by decide) rfl middle stopped hpc 1 heF.1 heF.2
  refine ⟨28+(t+2),final,?_,program_halted final rfl,rfl,?_,?_⟩
  · rw [execute_add,heP,Option.bind_some,execute_add,heL,Option.bind_some]
    exact heT
  · nlinarith only [ht]
  · refine ⟨cache_pc_transfer (cache_frontier h (middle.indices 114108)) (address 6),?_⟩
    change Function.update middle.indices 31 (middle.indices 114108) 31=_
    simpa only [Function.update_self] using h.output_end

end NLAIndividualReferenceSelectorFrontRoot
end
