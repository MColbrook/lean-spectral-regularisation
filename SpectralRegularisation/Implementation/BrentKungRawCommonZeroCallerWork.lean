module

public import SpectralRegularisation.Implementation.BrentKungRawCommonZeroExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawCommonZeroCaller
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungRawCommonZeroProgram NLABrentKungRawCommonZeroSetup
  NLABrentKungRawSaturationAlgebra NLABrentKungRawCommonZeroExecution NLABrentKungCommonZeroAlgebra

theorem rawCommonZeroProgram_length (power : ℕ) :
    (rawCommonZeroProgram power).length=address power 5+1 := by
  rw [root_split power 5 (by decide)]
  have hAfter : afterBlocks power 5=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length power 5 (by decide)]
  rfl

theorem rawCommonZeroProgram_in_caller (before after : Program) (stop : Instruction) (power NW NV NF wbase vbase fbase B : ℕ) (hPower : 0 < power)
    (W v f : Polynomial ℂ) (hW : W≠0) (hWSupport : W.degree < (NW : WithBot ℕ))
    (hVSupport : v.degree < (NV : WithBot ℕ)) (hFSupport : f.degree < (NF : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B) (hFBefore : fbase+2*NF ≤ B)
    (initial : MachineState) (hpc : initial.pc=before.length) (hInput : Inputs NW NV NF wbase vbase fbase B initial)
    (hWWords : ∀ i < NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i < NV,readComplex initial.memory vbase i=v.coeff i)
    (hFWords : ∀ i < NF,readComplex initial.memory fbase i=f.coeff i) :
    let M:=computedModulus W v
    let D:=computedDivisor W v
    ∃ ticks final,execute (embedProgram before (rawCommonZeroProgram power) after stop) ticks initial=some final ∧
      (embedProgram before (rawCommonZeroProgram power) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address power 5 ∧
      M.Monic ∧ IsCoprime M v ∧ D.Monic ∧ D*M=NLABrentKungRawPowerGeometry.normalizedModulus W ∧
      final.indices 0=M.natDegree+1 ∧ final.indices 1=M.natDegree ∧ M.natDegree ≤ W.natDegree ∧
      final.indices 19=(if 0<(commonGcd D f).natDegree then 1 else 0) ∧
      (final.indices 19=1 ↔ ∃ z,W.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z) ∧
      (final.indices 19=0 ↔ ¬∃ z,W.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z) ∧
      (∀ i < M.natDegree+1,readComplex final.memory (final.indices 16) i=M.coeff i) ∧
      final.indices 20=D.natDegree+1 ∧
      (∀ i < D.natDegree+1,readComplex final.memory (final.indices 21) i=D.coeff i) ∧
      final.indices 21+2*(D.natDegree+1) ≤ final.indices 16 ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(M.natDegree+1) ≤ final.indices 17 ∧
      final.indices 18=B ∧
      (∀ x,x < B ∨ final.indices 17 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,29200 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ rawCommonClock power NW NV NF W.natDegree D.natDegree := by
  let s : MachineState:={initial with pc:=0}
  have hInputs : Inputs NW NV NF wbase vbase fbase B s :=
    ⟨hInput.modulus_count,hInput.denominator_count,hInput.numerator_count,hInput.modulus,
      hInput.denominator,hInput.numerator,hInput.arena⟩
  obtain ⟨ticks,result,hRun,hHalt,hPc,hMonic,hCoprime,hDMonic,hFactor,hCount,hDegree,hDegreeLe,hFlag,
      hYes,hNo,hWords,hDCount,hDWords,hDSpan,hBase,hSpan,hB,hMemory,hIndices,hReals,hClock⟩ :=
    NLABrentKungRawCommonZeroExecution.rawCommonZeroProgram_correct power NW NV NF wbase vbase fbase B hPower
      W v f hW hWSupport hVSupport hFSupport hWBefore hVBefore hFBefore s rfl hInputs hWWords hVWords hFWords
  have hStart : relocateState before.length s=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute before (rawCommonZeroProgram power) after stop ticks s result hRun
  rw [hStart] at hTrace
  exact ⟨ticks,relocateState before.length result,hTrace,
    embedProgram_halt_target before (rawCommonZeroProgram power) after stop result hHalt,
    by change before.length+result.pc=before.length+address power 5;rw [hPc],
    hMonic,hCoprime,hDMonic,hFactor,hCount,hDegree,hDegreeLe,hFlag,hYes,hNo,hWords,hDCount,hDWords,hDSpan,
    hBase,hSpan,hB,hMemory,hIndices,hReals,hClock⟩

end NLABrentKungRawCommonZeroCaller
end
