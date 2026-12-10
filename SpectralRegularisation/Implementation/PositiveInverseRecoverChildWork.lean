module

public import SpectralRegularisation.Implementation.PositiveInverseFirstDescentWork
public import SpectralRegularisation.Implementation.PositiveInverseOutputAssemblyWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseRecoverChild
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLAUniformPositiveInverseProgram NLAPositiveInverseLayout NLAPositiveInverseOperations
open NLAPositiveInverseReturns NLAPositiveInverseResultCopy NLAPositiveInverseControlFlow
open NLAMatrixMemoryRefinement

theorem recover_child {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n d stage base stack depth : ℕ) (hn : 1 ≤ n) (hD : d ≤ n) (hStage : stage ≤ 1)
    (s : MachineState) (hpc : s.pc = address scheme 5)
    (hN : s.indices 1100 = d) (hBase : s.indices 1200 = childBase q R base n)
    (hCursor : s.indices 1201 = stack+3) (hDepth : s.indices 1202 = depth+1)
    (hZero : s.indices 1110 = 0) (hOne : s.indices 1111 = 1) (hTwo : s.indices 1112 = 2)
    (hWords : ∀ i < 3, s.memory (stack+i) = ([n,stage,d].getD i 0 : ℝ)) :
    ∃ ticks final, execute (inverseProgram scheme) ticks s = some final ∧
      final.pc = address scheme (if stage=0 then 9 else 12) ∧
      ticks ≤ 120*(n*n+1) ∧ Controls n d stage base stack depth final ∧
      readMatrix final.memory (slot base n (if stage=0 then 12 else 20)) d =
        readMatrix s.memory (childBase q R base n+2*d*d) d ∧
      (∀ a, a < slot base n (if stage=0 then 12 else 20) ∨
        slot base n (if stage=0 then 12 else 20)+2*d*d ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 1250 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  have heGuard := return_to_pop scheme depth s hpc hDepth hOne
  let guarded : MachineState := {s with pc := address scheme 6}
  obtain ⟨tPop,popped,hPop,hPopPc,htPop,hPopped,hOutput,hPopMemory,hPopIndex,hPopReal⟩ :=
    pop_execution_local_bound scheme n d stage base stack depth hn hStage hD guarded rfl
      hN hBase hCursor hDepth hZero hOne hTwo hWords
  have hChoice : execute (inverseProgram scheme) 1 popped =
      some {popped with pc := address scheme (if stage=0 then 8 else 11)} := by
    by_cases hs : stage=0
    · simpa only [hs,ite_true] using choose_first_child scheme popped hPopPc
        (hPopped.stage.trans hs) hPopped.one
    · have hs1 : stage=1 := by omega
      simpa only [hs,ite_false] using choose_second_child scheme popped hPopPc
        (hPopped.stage.trans hs1) hPopped.one
  let chosen : MachineState := {popped with pc := address scheme (if stage=0 then 8 else 11)}
  let target := if stage=0 then 12 else 20
  obtain ⟨tCopy,result,hCopy,htCopy,hResult,hValue,hm,hi,hr⟩ := child_output_trace q R n d stage base stack depth
    target hD (by dsimp [target];split <;> omega) chosen (hPopped.with_pc _) hOutput
  have heCopy : execute (inverseProgram scheme) tCopy chosen =
      some {result with pc := address scheme (if stage=0 then 9 else 12)} := by
    by_cases hs : stage=0
    · have hCopy' : ChainExecution (sources scheme 8) chosen tCopy result := by
        simpa only [sources,target,hs,ite_true] using hCopy
      simpa only [hs,ite_true,nextBlock] using execute_sources scheme 8 tCopy (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simp [sources,copyChildOutputSources]) chosen result (by simp [chosen,hs]) hCopy'
    · have hCopy' : ChainExecution (sources scheme 11) chosen tCopy result := by
        simpa only [sources,target,hs,ite_false] using hCopy
      simpa only [hs,ite_false,nextBlock] using execute_sources scheme 11 tCopy (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simp [sources,copyChildOutputSources]) chosen result (by simp [chosen,hs]) hCopy'
  let final : MachineState := {result with pc := address scheme (if stage=0 then 9 else 12)}
  have he : execute (inverseProgram scheme) (1+tPop+1+tCopy) s = some final := by
    rw [show 1+tPop+1+tCopy = 1+(tPop+(1+tCopy)) by omega,execute_add,heGuard,Option.bind_some,
      execute_add,hPop,Option.bind_some,execute_add,hChoice,Option.bind_some]
    exact heCopy
  refine ⟨1+tPop+1+tCopy,final,he,rfl,?_,hResult.with_pc _,?_,?_,?_,?_⟩
  · have hSquare : n ≤ n*n := by nlinarith only [hn]
    nlinarith only [htPop,htCopy,hSquare,hn]
  · exact hValue.trans (congrArg (fun memory => readMatrix memory (childBase q R base n+2*d*d) d) hPopMemory)
  · intro a ha
    exact (hm a ha).trans (congrFun hPopMemory a)
  · intro i hi'
    exact (hi i (by omega) (by omega)).trans (hPopIndex i hi')
  · intro i hi'
    exact (hr i (by omega)).trans (hPopReal i (by omega))

end NLAPositiveInverseRecoverChild
