module

public import SpectralRegularisation.Implementation.BrentKungRawSaturationExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawSaturationCaller
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungRawSaturationProgram NLABrentKungRawSaturationSetup
  NLABrentKungRawSaturationAlgebra NLABrentKungRawSaturationDivisionSetup

theorem saturationProgram_length (power : ℕ) :
    (saturationProgram power).length=address power 9+1 := by
  rw [root_split power 9 (by decide)]
  have hAfter : afterBlocks power 9=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length power 9 (by decide)]
  rfl

/-- The raw saturation program can be placed after an arbitrary caller prefix.
The caller's stop is fetched and remains unexecuted. -/
theorem saturationProgram_in_caller (before after : Program) (stop : Instruction)
    (power NW NV wbase vbase B : ℕ) (hPower : 0 < power)
    (W v : Polynomial ℂ) (hW : W≠0) (hWSupport : W.degree < (NW : WithBot ℕ))
    (hVSupport : v.degree < (NV : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B)
    (s : MachineState) (hpc : s.pc=before.length) (hInput : Inputs NW NV wbase vbase B s)
    (hWWords : ∀ i < NW,readComplex s.memory wbase i=W.coeff i)
    (hVWords : ∀ i < NV,readComplex s.memory vbase i=v.coeff i) :
    let M:=computedModulus W v
    let D:=computedDivisor W v
    let P:=NLAPolynomialRemainderNodeCalls.workCapacity (W.natDegree+1) D.natDegree
    ∃ ticks final,execute (embedProgram before (saturationProgram power) after stop) ticks s=some final ∧
      (embedProgram before (saturationProgram power) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address power 9 ∧
      M.Monic ∧ IsCoprime M v ∧ D.Monic ∧ D*M=NLABrentKungRawPowerGeometry.normalizedModulus W ∧
      final.indices 0=M.natDegree+1 ∧ final.indices 1=M.natDegree ∧ M.natDegree ≤ W.natDegree ∧
      (∀ i < M.natDegree+1,readComplex final.memory (final.indices 16) i=M.coeff i) ∧
      final.indices 27105=D.natDegree+1 ∧
      (∀ i < D.natDegree+1,readComplex final.memory (final.indices 27106) i=D.coeff i) ∧
      final.indices 27106+2*(D.natDegree+1) ≤ final.indices 16 ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(M.natDegree+1) ≤ final.indices 17 ∧ final.indices 18=B ∧
      (∀ x,x < B ∨ final.indices 17 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,27200 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=s.registers i) ∧
      (ticks : ℝ) ≤ quotientClock power NW NV W.natDegree D.natDegree+
        (30*P+(normalizationAssignments power).length+finishAssignments.length+21 : ℕ) := by
  let initial : MachineState := {s with pc:=0}
  have hInitial : Inputs NW NV wbase vbase B initial :=
    ⟨hInput.modulus_count,hInput.base_count,hInput.modulus_base,hInput.base_base,hInput.arena⟩
  obtain ⟨ticks,result,hRun,hHalt,hPc,hMonic,hCoprime,hDMonic,hFactor,hCount,hDegree,hDegreeLe,
      hWords,hDCount,hDWords,hDSpan,hBase,hSpan,hB,hMemory,hIndices,hReals,hClock⟩ :=
    NLABrentKungRawSaturationExecution.saturationProgram_correct power NW NV wbase vbase B hPower
      W v hW hWSupport hVSupport hWBefore hVBefore initial rfl hInitial hWWords hVWords
  have hStart : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute before (saturationProgram power) after stop ticks initial result hRun
  rw [hStart] at hTrace
  exact ⟨ticks,relocateState before.length result,hTrace,
    embedProgram_halt_target before (saturationProgram power) after stop result hHalt,
    by change before.length+result.pc=before.length+address power 9;rw [hPc],
    hMonic,hCoprime,hDMonic,hFactor,hCount,hDegree,hDegreeLe,hWords,hDCount,hDWords,hDSpan,
    hBase,hSpan,hB,hMemory,hIndices,hReals,hClock⟩

end NLABrentKungRawSaturationCaller
end
