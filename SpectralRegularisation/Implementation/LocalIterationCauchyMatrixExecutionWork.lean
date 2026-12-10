module

public import SpectralRegularisation.Implementation.LocalIterationCauchyMatrixOuterWork
public import SpectralRegularisation.Implementation.LocalIterationCauchyMatrixRuntimeWork

@[expose] public section

/-! Whole actual rectangular Cauchy matrix and derivative tables from
stored transposed rows. Initial allocation, both ordinary loops, all
entry calls and the final publication are executed internally. This is
not the still-separate conversion from untransposed stored S/Q. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyMatrixExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALocalIterationCauchyWeightsData NLALocalIterationCauchyMatrixData
  NLALocalIterationCauchyMatrixProgram NLALocalIterationCauchyMatrixCache
  NLALocalIterationCauchyMatrixSetup NLALocalIterationCauchyMatrixPrefix

theorem prepared_pc (b next : ℕ) (args : List NLANaturalIndexCode.Assignment) (t : MachineState) :
    (prepared b next args t).pc=address next := rfl

theorem matrixProgram_correct (initial : MachineState) (hpc : initial.pc=0)
    (hb : SourcesBefore initial) (ha : Away initial) :
    ∃ ticks final,execute matrixProgram ticks initial=some final ∧ Halted matrixProgram final ∧
      final.pc=address 8 ∧
      ticks ≤ clock (order initial) (rightRank initial) (leftRank initial) (queries initial) ∧
      NLALocalIterationCauchyMatrixData.Result initial final := by
  let ready:=prepared 0 1 initialAssignments initial
  have hp0 : initial.pc=address 0:=by
    have h0 : address 0=0:=rfl
    exact hpc.trans h0.symm
  have heReady : execute matrixProgram 28 initial=some ready:=
    setup_execution 0 1 initialAssignments (by decide) rfl initial hp0
  have hcReady : Cache initial 0 0 0 ready:=initial_prepared initial
  have hPrefixReady : Prefix initial 0 ready:=initial_prefix initial
  obtain ⟨tOuter,done,βfinal,heOuter,hpDone,htOuter,hcDone,hPrefixDone⟩:=
    NLALocalIterationCauchyMatrixOuter.outer_iterate initial hb ha (leftRank initial)
      0 0 0 ready (by omega) (prepared_pc 0 1 initialAssignments initial)
      hcReady hPrefixReady (by simp)
  have hCount : 0+leftRank initial*rightRank initial=rightRank initial*leftRank initial:=by ring
  rw [hCount] at hcDone hPrefixDone
  let final:=prepared 7 8 returnAssignments done
  have heReturn : execute matrixProgram 8 done=some final:=
    setup_execution 7 8 returnAssignments (by decide) rfl done hpDone
  have hpFinal : final.pc=address 8:=prepared_pc 7 8 returnAssignments done
  have hPrefixFinal : Prefix initial (rightRank initial*leftRank initial) final:=
    hPrefixDone.prepared returnAssignments (by simp)
  obtain ⟨hM,hS,hR,hV,hD,hF,hA⟩:=return_values hcDone
  have heAll : execute matrixProgram (28+tOuter+8) initial=some final:=by
    rw [execute_add,execute_add,heReady,Option.bind_some,heOuter,Option.bind_some,heReturn]
  have hClock : 28+tOuter+8 ≤ clock (order initial) (rightRank initial) (leftRank initial) (queries initial):=by
    calc
      _ ≤ 28+(leftRank initial*(rightRank initial*
          (NLALocalIterationCauchyEntryProgram.clock (order initial) (queries initial)+8)+6)+1)+8:=by omega
      _ = _:=by unfold clock;ring
  refine ⟨28+tOuter+8,final,heAll,root_halted final hpFinal,hpFinal,hClock,
    hM,hS,hR,hV,hD,hF,hA,?_,?_,hPrefixFinal.memory,hPrefixFinal.indices,hPrefixFinal.registers⟩
  · intro α hα β hβ j hj
    rw [hV]
    exact hPrefixFinal.values α hα β hβ
      (NLALocalIterationCauchyMatrixLayout.entry_lt _ _ _ _ hα hβ) j hj
  · intro α hα β hβ j hj
    rw [hD]
    exact hPrefixFinal.derivatives α hα β hβ
      (NLALocalIterationCauchyMatrixLayout.entry_lt _ _ _ _ hα hβ) j hj

theorem exists_fixed_matrix : ∃ p : Program,∃ C : ℕ,0<C ∧
    ∀ initial : MachineState,initial.pc=0 → SourcesBefore initial → Away initial →
    ∃ ticks final,execute p ticks initial=some final ∧ Halted p final ∧
      ticks ≤ C*rightRank initial*leftRank initial*(order initial+queries initial+4)*
        (NLAFFTClientScalarLogBounds.logSize (order initial+queries initial+4))^5+
        6*leftRank initial+37 ∧ NLALocalIterationCauchyMatrixData.Result initial final := by
  refine ⟨matrixProgram,NLALocalIterationCauchyMatrixRuntime.rateConstant,
    NLALocalIterationCauchyMatrixRuntime.rateConstant_pos,?_⟩
  intro initial hp hb ha
  obtain ⟨ticks,final,he,hh,hpf,ht,hResult⟩:=matrixProgram_correct initial hp hb ha
  exact ⟨ticks,final,he,hh,ht.trans (NLALocalIterationCauchyMatrixRuntime.clock_bound _ _ _ _),hResult⟩

end NLALocalIterationCauchyMatrixExecution
end

