module

/- Attributed source port of InterpolationResultPointerWork; original pinned source SHA256 edf3968aa8ea9e4d5f3abe8fe6af332a9b41a43634602683435e34f1c0c533bb. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialInterpolationExecutionWork

@[expose] public section

/-! Strengthened caller projection from the checked scalar root execution.
The existing caller omitted the explicit coefficient-address identity. This
separate wrapper derives the needed lower bound without changing that API. -/
noncomputable section
namespace NLAFFTClientInterpolationResultPointer
open DeterministicSpectralRegularisation

theorem rootProgram_in_caller (before after : Program) (stop : Instruction)
    (k m source valuesSource B : ℕ) (hk : 32 ≤ k)
    (points values : ℕ → ℂ) (hDistinct : Set.InjOn points (↑(Finset.range m)))
    (hPointBefore : source+2*m ≤ B) (hValuesBefore : valuesSource+2*m ≤ B)
    (s : MachineState) (hpc : s.pc=before.length) (hM : s.indices 0=m)
    (hSource : s.indices 15=source) (hValuesSource : s.indices 16=valuesSource)
    (hB : s.indices 17=B)
    (hPoints : ∀ i < m, NLAPolynomialDegree.readComplex s.memory source i=points i)
    (hValues : ∀ i < m, NLAPolynomialDegree.readComplex s.memory valuesSource i=values i) :
    ∃ ticks final,
      execute (embedProgram before (NLAFFTClientPolynomialInterpolationProgram.rootProgram k) after stop) ticks s=some final ∧
      (embedProgram before (NLAFFTClientPolynomialInterpolationProgram.rootProgram k) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+NLAFFTClientPolynomialInterpolationProgram.address k 10 ∧
      ticks ≤ NLAFFTClientPolynomialInterpolationExecution.interpolationClock k m ∧
      final.indices 3114=2^(Nat.clog 2 m)+1 ∧ B ≤ final.indices 3116 ∧
      (∀ c < final.indices 3114,
        NLAPolynomialDegree.readComplex final.memory (final.indices 3116) c=
          (NLAPolynomialInterpolationAlgebra.interpolant m points values).coeff c) ∧
      (∀ i < m, NLAPolynomialDegree.readComplex final.memory source i=points i) ∧
      (∀ i < m, NLAPolynomialDegree.readComplex final.memory valuesSource i=values i) ∧
      (∀ z, (z<B ∨ NLAFFTClientPolynomialInterpolationLayout.endAddress k m B ≤ z) →
        final.memory z=s.memory z) ∧
      (∀ r, 4040 ≤ r → final.indices r=s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r=s.registers r) := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨ticks,final,he,hh,hpf,ht,hCount,hPointer,hCoeffs,hDeg,hEval,hNodes,hVals,hMem,hIdx,hReals⟩ :=
    NLAFFTClientPolynomialInterpolationExecution.rootProgram_correct k m source valuesSource B hk
      points values hDistinct hPointBefore hValuesBefore initial rfl hM hSource hValuesSource hB hPoints hValues
  have hLower : B ≤ final.indices 3116 := by
    rw [hPointer]
    have h := NLAFFTClientPolynomialInterpolationLayout.weightBase_ge k m B
    dsimp only [NLAFFTClientPolynomialWeightedTreeInvariant.weightedBase,
      NLAPolynomialProductTreeLayout.levelBase,NLAFFTClientPolynomialInterpolationLayout.weightedTreeBase]
    omega
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length final,?_,?_,?_,ht,hCount,hLower,
    hCoeffs,hNodes,hVals,hMem,hIdx,hReals⟩
  · simpa only [hStart] using embedProgram_execute before
      (NLAFFTClientPolynomialInterpolationProgram.rootProgram k) after stop ticks initial final he
  · exact embedProgram_halt_target before (NLAFFTClientPolynomialInterpolationProgram.rootProgram k) after stop final hh
  · change before.length+final.pc=before.length+NLAFFTClientPolynomialInterpolationProgram.address k 10
    rw [hpf]

end NLAFFTClientInterpolationResultPointer
