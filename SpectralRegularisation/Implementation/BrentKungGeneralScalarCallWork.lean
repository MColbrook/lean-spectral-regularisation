module

public import SpectralRegularisation.Implementation.BrentKungGeneralSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungGeneralScalarCall
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungGeneralProgram NLABrentKungScalarOutput

theorem scalar_trace (backend : UniformBackend) (power B n : ℕ) (s : MachineState)
    (hpc : s.pc=address backend power 5) (hBase : s.indices 16=B) (hValue : s.indices 29300=n) :
    ∃ final,execute (generalProgram backend power) 10 s=some final ∧
      final.pc=address backend power 8 ∧ final.indices 0=1 ∧ final.indices 16=B ∧ final.indices 17=B+2 ∧
      (∀ i<1,readComplex final.memory B i=(C (n : ℂ)).coeff i) ∧
      (∀ x,x<B ∨ B+2 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,29400 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,2 ≤ i → final.registers i=s.registers i) := by
  let source : MachineState:={s with pc:=0}
  let result:=scalarResult source
  have hRun:=scalarProgram_execute source rfl
  obtain ⟨hCount,hOut,hEnd,hWords⟩:=scalarResult_output source
  refine ⟨callResult backend power 5 8 result,
    execute_call backend power 5 8 scalarProgram (by decide) rfl s result hpc 9 hRun
      (scalarProgram_halted source),rfl,hCount,?_,?_,?_,?_,?_,?_⟩
  · exact hOut.trans hBase
  · change result.indices 17=B+2
    change result.indices 17=source.indices 16+2 at hEnd
    rw [show source.indices 16=B from hBase] at hEnd
    exact hEnd
  · intro i hi
    change readComplex result.memory B i=(C (n : ℂ)).coeff i
    have h:=hWords i hi
    change readComplex result.memory (source.indices 16) i=(C (source.indices 29300 : ℂ)).coeff i at h
    simpa only [show source.indices 16=B from hBase,show source.indices 29300=n from hValue] using h
  · intro x hx
    exact scalarResult_memory source x (by simpa only [source,hBase] using hx)
  · intro i hi
    exact scalarResult_indices source i hi
  · intro i hi
    exact scalarResult_registers source i hi

end NLABrentKungGeneralScalarCall
end
