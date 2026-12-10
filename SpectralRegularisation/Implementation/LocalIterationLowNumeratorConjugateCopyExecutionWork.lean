module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorConjugateCopyArgumentsWork

@[expose] public section

/-! Actual linear conjugate/copyback endpoint. The complete source may
overlap the early destination. Both are separated from the late temporary,
and every output word comes from the actual conjugation and copy traces. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorConjugateCopyExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLAPolynomialDegree
open NLALocalIterationLowNumeratorConjugateCopyProgram NLALocalIterationLowNumeratorConjugateCopyData
open NLALocalIterationLowNumeratorConjugateCopyArguments

theorem result_output_pc {count S T D : ℕ} {initial final : MachineState}
    (h : Result count S T D initial final) (pc : ℕ) : Result count S T D initial {final with pc:=pc} := by
  exact ⟨h.words,h.memory,h.indices,h.registers,by exact {h.inputs with}⟩

theorem conjugateCopyProgram_correct (count S T D : ℕ) (initial : MachineState) (hp : initial.pc=0)
    (h : Inputs count S T D initial) (hST : S+2*count <= T) (hDT : D+2*count <= T) :
    ∃ ticks final,execute conjugateCopyProgram ticks initial=some final ∧ Halted conjugateCopyProgram final ∧
      ticks <= clock count ∧ Result count S T D initial final := by
  let a:=run initialAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct initialAssignments {initial with pc:=0} rfl
  have h0 : Inputs count S T D {initial with pc:=0}:=by exact {h with}
  have ha : Cache count S T D a:=initial_cache h0
  have ha0 : Cache count S T D {a with pc:=0}:=by exact {ha with}
  let b:=run conjugateAssignments {a with pc:=0}
  obtain ⟨heB,hhB,_⟩:=program_correct conjugateAssignments {a with pc:=0} rfl
  obtain ⟨hb,hcb,hcounter⟩:=conjugate_values ha0
  have hcb0 : NLALocalIterationMixedMomentConjugateData.Cache count S T {b with pc:=0}:=by exact {hcb with}
  obtain ⟨tg,g,heG,hhG,htG,hG⟩:=NLALocalIterationMixedMomentConjugateLoop.conjugateProgram_correct
    count S T {b with pc:=0} rfl hcb0 hcounter hST
  have hg : Cache count S T D g:=hb.transfer (fun i hi=>hG.indices i
    (by unfold Protected at hi;omega) (by unfold Protected at hi;omega))
  have hg0 : Cache count S T D {g with pc:=0}:=by exact {hg with}
  let c:=run copyAssignments {g with pc:=0}
  obtain ⟨heC,hhC,_⟩:=program_correct copyAssignments {g with pc:=0} rfl
  obtain ⟨hc,hcount,hsource,houtput⟩:=copy_values hg0
  obtain ⟨tz,z,heZ,hhZ,_,htZ,_,_,_,hwZ,hmZ,hiZ,hrZ⟩:=
    NLAComplexArrayCopy.copyProgram_correct count T D (Or.inl hDT) {c with pc:=0}
      rfl hcount hsource houtput
  have hCopyHigh : ∀ i,59700 <= i → z.indices i=c.indices i := by
    intro i hi
    exact hiZ i (by omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)
  have hz : Cache count S T D z:=hc.transfer (fun i hi=>hCopyHigh i (by unfold Protected at hi;omega))
  have hmA : a.memory=initial.memory:=run_memory initialAssignments {initial with pc:=0}
  have hmBA : b.memory=initial.memory:=(run_memory conjugateAssignments {a with pc:=0}).trans hmA
  have hmC : c.memory=g.memory:=run_memory copyAssignments {g with pc:=0}
  have hResult : Result count S T D initial z := by
    refine ⟨?_,?_,?_,?_,hz.toInputs⟩
    · intro k hk
      have w:=hwZ k hk
      rw [hmC,hG.words k hk,hmBA] at w
      exact w
    · intro x hxT hxD
      exact (hmZ x hxD).trans ((congrFun hmC x).trans ((hG.memory x hxT).trans (congrFun hmBA x)))
    · intro i hi
      exact (hCopyHigh i (by unfold Outside at hi;omega)).trans
        ((setup_outside copyAssignments (by simp [setups]) {g with pc:=0} i hi).trans
        ((hG.indices i (by unfold Outside at hi;omega) (by unfold Outside at hi;omega)).trans
        ((setup_outside conjugateAssignments (by simp [setups]) {a with pc:=0} i hi).trans
        (initial_index {initial with pc:=0} i (by unfold Outside at hi;omega)))))
    · intro i hi
      exact (hrZ i (by omega)).trans ((congrFun (run_reals copyAssignments {g with pc:=0}) i).trans
        ((hG.registers i hi).trans ((congrFun (run_reals conjugateAssignments {a with pc:=0}) i).trans
        (congrFun (run_reals initialAssignments {initial with pc:=0}) i))))
  let ticks:=1+1+(7+1+(tg+1+(3+1+(tz+1+0))))
  have hTrace : ChainExecution sources initial ticks z:=
    .cons _ _ initial a z 1 _ heA hhA (.cons _ _ a b z 7 _ heB hhB
      (.cons _ _ b g z tg _ heG hhG (.cons _ _ g c z 3 _ heC hhC
      (.cons _ [] c z z tz 0 heZ hhZ (.nil z)))))
  refine ⟨ticks,{z with pc:=size},chain_executes initial z ticks hp hTrace,
    program_halted _ rfl,?_,result_output_pc hResult size⟩
  dsimp [ticks,clock]
  omega

end NLALocalIterationLowNumeratorConjugateCopyExecution
end
