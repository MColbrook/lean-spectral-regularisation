module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorGreedyLoopWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorGreedyResultWork

@[expose] public section

/-! Whole actual one-weight kernel with internally generated integer
exponent, actual publication, and an honest depth-dependent clock. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorGreedyRoot
open DeterministicSpectralRegularisation NLAIndividualReferenceSelectorGreedyCode
  NLAIndividualReferenceSelectorGreedySteps NLAIndividualReferenceSelectorGreedyCache
  NLAIndividualReferenceSelectorGreedyResult NLAIndividualReferenceSelectorGreedyMath
  NLAIndividualReferenceSelectorPowerMath

def selected (initial : MachineState) : ℕ :=
  if initial.registers 17<ratioValue initial then
    greedy (ratioValue initial) (initial.indices 114181) 0 1 else 0

theorem program_correct (initial : MachineState) (hp : initial.pc=0)
    (hTable : ∀ i,i < initial.indices 114181 →
      initial.memory (initial.indices 114180+i)=powerValue i) :
    ∃ ticks final,execute greedyProgram ticks initial=some final ∧ Halted greedyProgram final ∧
      ticks ≤ 10*initial.indices 114181+15 ∧ Result initial (selected initial) final := by
  have heP:=prepared_execute initial hp
  have hPrepared:=prepared_cache initial
  by_cases hActive : initial.registers 17<ratioValue initial
  · let before : MachineState := {prepared initial with pc:=11}
    have heA : execute greedyProgram 1 (prepared initial)=some before := by
      simpa only [if_pos hActive] using activation_execute initial
    obtain ⟨t,q,middle,heL,ht,hpc,hMiddle⟩:=NLAIndividualReferenceSelectorGreedyLoop.iterate
      initial hTable (initial.indices 114181) 0 1 before (by omega) rfl
      (cache_pc_transfer hPrepared 11)
    refine ⟨10+(1+(t+3)),published middle,?_,published_halted middle,by omega,?_⟩
    · rw [execute_add,heP,Option.bind_some,execute_add,heA,Option.bind_some,
        execute_add,heL,Option.bind_some]
      exact publish_execute middle hpc
    · simpa only [selected,if_pos hActive] using publish_result hMiddle
  · let before : MachineState := {prepared initial with pc:=21}
    have heA : execute greedyProgram 1 (prepared initial)=some before := by
      simpa only [if_neg hActive] using activation_execute initial
    refine ⟨14,published before,?_,published_halted before,by omega,?_⟩
    · rw [show (14:ℕ)=10+(1+3) by decide,execute_add,heP,Option.bind_some,
        execute_add,heA,Option.bind_some]
      exact publish_execute before rfl
    · simpa only [selected,if_neg hActive] using publish_result (cache_pc_transfer hPrepared 21)

end NLAIndividualReferenceSelectorGreedyRoot
end
