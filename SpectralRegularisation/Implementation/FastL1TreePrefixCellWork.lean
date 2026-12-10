module

public import SpectralRegularisation.Implementation.FastL1TreePrefixProgramWork
public import SpectralRegularisation.Implementation.FastL1MinimumAccumulatorCorrectWork

@[expose] public section

/-! Actual subtree-cell query followed by scalar accumulation, in the
fixed prefix program. The query excludes the original label before the
union minimum is formed, with an explicit empty flag throughout. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreePrefixCell
open DeterministicSpectralRegularisation NLAFastL1TopTwo NLAFastL1TopTwoCellData
  NLAFastL1TopTwoCaller NLAFastL1TopTwoMinimumBridge
  NLAFastL1MinimumAccumulatorCorrect NLAFastL1TreePrefixProgram

theorem minimum_at_frame (s t : MachineState) (flag value : ℕ) (f : ℕ → ℝ) (S : Finset ℕ)
    (hFlag : t.registers flag=s.registers flag) (hValue : t.registers value=s.registers value)
    (h : MinimumAt s flag value f S) : MinimumAt t flag value f S := by
  unfold MinimumAt
  rw [hFlag,hValue]
  exact h

theorem cell_accumulate_correct (s : MachineState) (hp : s.pc=31) (base q : ℕ)
    (f : ℕ → ℝ) (S T : Finset ℕ) (first second : Option ℕ)
    (hBase : s.indices 114410=base) (hQ : s.registers 7=(q:ℝ))
    (hCell : Cell s.memory base f first second) (hBest : BestTwo f T first second)
    (hOld : MinimumAt s 12 13 f S) :
    ∃ ticks final,execute prefixProgram ticks s=some final ∧
      prefixProgram[final.pc]?=some (.indexBranchLT 114610 114614 60 61) ∧
      MinimumAt final 12 13 f (S∪T.erase q) ∧ final.memory=s.memory ∧
      (∀ i,i<114421 ∨ 114429 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,18 ≤ i → final.registers i=s.registers i) ∧
      final.registers 7=s.registers 7 ∧ final.registers 14=s.registers 14 ∧ ticks ≤ 25 := by
  have hpc : s.pc=queryHeader.length:=by simpa only [header_length] using hp
  obtain ⟨tq,c,hQuery,hFetch,hValue,hMemQ,hIQ,hRQ,hSix,hSeven,htQ⟩:=
    query_in_caller queryHeader (accumulateCode++finishCode) (.copy 0 0 53)
      s hpc base f q first second hBase hQ hCell
  rw [←query_embed] at hQuery hFetch
  have hNew : MinimumAt c 10 11 f (T.erase q):=
    query_minimum_at c f _ (value_minimum c f _ _ hValue (without_minimum hBest q))
  have hOldC : MinimumAt c 12 13 f S:=minimum_at_frame s c 12 13 f S (hRQ 12 (by omega))
    (hRQ 13 (by omega)) hOld
  let returned : MachineState:={c with pc:=53}
  have hReturn : execute prefixProgram 1 c=some returned:=by
    simp [execute,step,hFetch,returned]
  have hpcA : returned.pc=(queryHeader++queryCode).length:=by
    simp [returned,header_length,queryCode_length]
  obtain ⟨ta,final,hAcc,hMode,hMin,hMemA,hIA,hRA,htA⟩:=
    accumulator_in_caller (queryHeader++queryCode) finishCode (.indexBranchLT 114610 114614 60 61)
      returned hpcA f S (T.erase q) hOldC hNew
  rw [←accumulate_embed] at hAcc hMode
  refine ⟨tq+1+ta,final,?_,hMode,hMin,hMemA.trans hMemQ,?_,?_,?_,?_,by omega⟩
  · rw [show tq+1+ta=tq+(1+ta) by omega,execute_add,hQuery,Option.bind_some,
      execute_add,hReturn,Option.bind_some]
    exact hAcc
  · intro i hi
    exact (congrFun hIA i).trans (hIQ i hi)
  · intro i hi
    exact (hRA i (by omega)).trans (hRQ i (by omega))
  · exact (hRA 7 (by omega)).trans hSeven
  · exact (hRA 14 (by omega)).trans (hRQ 14 (by omega))

end NLAFastL1TreePrefixCell
end
