module

public import SpectralRegularisation.Implementation.BrentKungInverseRepresentativeExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungInverseRepresentativeCaller
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungInverseRepresentativeProgram NLABrentKungInverseRepresentativeSetup
  NLABrentKungInverseRepresentativeExecution NLABrentKungInverseRepresentativeCost
  NLABrentKungTraceFunctional

theorem inverseRepresentativeProgram_length
    (backend : NLAExternalUniformMatrixBackend.UniformBackend) (power : ℕ) :
    (inverseRepresentativeProgram backend power).length=address backend power 6+1 := by
  rw [root_split backend power 6 (by decide)]
  have hAfter : afterBlocks backend power 6=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length backend power 6 (by decide)]
  rfl

/-- The complete computed-inverse representative can be called from an arbitrary
prefix. Its final stop is fetched but is not executed or charged. -/
theorem inverseRepresentativeProgram_in_caller (before after : Program) (stop : Instruction)
    (backend : NLAExternalUniformMatrixBackend.UniformBackend)
    (power NP NV e a b m B : ℕ) (hPower : 0 < power) (he : 0 < e)
    (f v M : Polynomial ℂ) (hf : f.degree < (NP : WithBot ℕ)) (hv : v.degree < (NV : WithBot ℕ))
    (hM : M.Monic) (hDegree : M.natDegree=e) (hCoprime : IsCoprime M v)
    (ha : a+2*NP ≤ B) (hb : b+2*NV ≤ B) (hm : m+2*(e+1) ≤ B)
    (s : MachineState) (hpc : s.pc=before.length) (hInputs : Inputs NP NV e a b m B s)
    (hFWords : ∀ i < NP,readComplex s.memory a i=f.coeff i)
    (hVWords : ∀ i < NV,readComplex s.memory b i=v.coeff i)
    (hMWords : ∀ i < e+1,readComplex s.memory m i=M.coeff i) :
    ∃ roots : Fin e → ℂ,M=rootPolynomial roots ∧ (∀ j,v.eval (roots j)≠0) ∧
    ∃ ticks final,execute (embedProgram before (inverseRepresentativeProgram backend power) after stop) ticks s=some final ∧
      (embedProgram before (inverseRepresentativeProgram backend power) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address backend power 6 ∧ final.indices 0=e+1 ∧
      (∀ i < e+1,readComplex final.memory (final.indices 16) i=
        (rootPolynomial (fun j=>f.eval (roots j)/v.eval (roots j))).coeff i) ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(e+1) ≤ final.indices 17 ∧
      (∀ x,x < B ∨ final.indices 17 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,26200 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=s.registers i) ∧
      (ticks : ℝ) ≤ inverseClock backend power NP NV e := by
  let initial : MachineState := {s with pc:=0}
  have hInitialInputs : Inputs NP NV e a b m B initial :=
    ⟨hInputs.numerator_count,hInputs.denominator_count,hInputs.degree,
      hInputs.numerator,hInputs.denominator,hInputs.modulus,hInputs.arena⟩
  obtain ⟨roots,hRoots,hNonzero,ticks,result,hRun,hHalt,hPc,hCount,hWords,hBase,hSpan,hMemory,hIndices,hReals,hClock⟩ :=
    inverseRepresentativeProgram_correct backend power NP NV e a b m B hPower he
      f v M hf hv hM hDegree hCoprime ha hb hm initial rfl hInitialInputs hFWords hVWords hMWords
  have hStart : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before (inverseRepresentativeProgram backend power) after stop ticks initial result hRun
  rw [hStart] at hTrace
  exact ⟨roots,hRoots,hNonzero,ticks,relocateState before.length result,hTrace,
    embedProgram_halt_target before (inverseRepresentativeProgram backend power) after stop result hHalt,
    by change before.length+result.pc=before.length+address backend power 6; rw [hPc],
    hCount,hWords,hBase,hSpan,hMemory,hIndices,hReals,hClock⟩

end NLABrentKungInverseRepresentativeCaller
end
