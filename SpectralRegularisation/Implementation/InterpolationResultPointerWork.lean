module

public import SpectralRegularisation.Implementation.PolynomialInterpolationExecutionWork

@[expose] public section

/-! Strengthened caller projection from the checked scalar root execution.
The existing caller omitted the explicit coefficient-address identity. This
separate wrapper derives the needed lower bound without changing that API. -/
noncomputable section
namespace NLAInterpolationResultPointer
open DeterministicSpectralRegularisation

theorem rootProgram_in_caller (before after : Program) (stop : Instruction)
    (k m source valuesSource B : ℕ) (hk : 2 ≤ k)
    (points values : ℕ → ℂ) (hDistinct : Set.InjOn points (↑(Finset.range m)))
    (hPointBefore : source+2*m ≤ B) (hValuesBefore : valuesSource+2*m ≤ B)
    (s : MachineState) (hpc : s.pc=before.length) (hM : s.indices 0=m)
    (hSource : s.indices 15=source) (hValuesSource : s.indices 16=valuesSource)
    (hB : s.indices 17=B)
    (hPoints : ∀ i < m, NLAPolynomialDegree.readComplex s.memory source i=points i)
    (hValues : ∀ i < m, NLAPolynomialDegree.readComplex s.memory valuesSource i=values i) :
    ∃ ticks final,
      execute (embedProgram before (NLAPolynomialInterpolationProgram.rootProgram k) after stop) ticks s=some final ∧
      (embedProgram before (NLAPolynomialInterpolationProgram.rootProgram k) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+NLAPolynomialInterpolationProgram.address k 10 ∧
      ticks ≤ NLAPolynomialInterpolationExecution.interpolationClock k m ∧
      final.indices 3114=2^(Nat.clog 2 m)+1 ∧ B ≤ final.indices 3116 ∧
      (∀ c < final.indices 3114,
        NLAPolynomialDegree.readComplex final.memory (final.indices 3116) c=
          (NLAPolynomialInterpolationAlgebra.interpolant m points values).coeff c) ∧
      (∀ i < m, NLAPolynomialDegree.readComplex final.memory source i=points i) ∧
      (∀ i < m, NLAPolynomialDegree.readComplex final.memory valuesSource i=values i) ∧
      (∀ z, (z<B ∨ NLAPolynomialInterpolationLayout.endAddress k m B ≤ z) →
        final.memory z=s.memory z) ∧
      (∀ r, 4040 ≤ r → final.indices r=s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r=s.registers r) := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨ticks,final,he,hh,hpf,ht,hCount,hPointer,hCoeffs,hDeg,hEval,hNodes,hVals,hMem,hIdx,hReals⟩ :=
    NLAPolynomialInterpolationExecution.rootProgram_correct k m source valuesSource B hk
      points values hDistinct hPointBefore hValuesBefore initial rfl hM hSource hValuesSource hB hPoints hValues
  have hLower : B ≤ final.indices 3116 := by
    rw [hPointer]
    have h := NLAPolynomialInterpolationLayout.weightBase_ge k m B
    dsimp only [NLAPolynomialWeightedTreeInvariant.weightedBase,
      NLAPolynomialProductTreeLayout.levelBase,NLAPolynomialInterpolationLayout.weightedTreeBase]
    omega
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length final,?_,?_,?_,ht,hCount,hLower,
    hCoeffs,hNodes,hVals,hMem,hIdx,hReals⟩
  · simpa only [hStart] using embedProgram_execute before
      (NLAPolynomialInterpolationProgram.rootProgram k) after stop ticks initial final he
  · exact embedProgram_halt_target before (NLAPolynomialInterpolationProgram.rootProgram k) after stop final hh
  · change before.length+final.pc=before.length+NLAPolynomialInterpolationProgram.address k 10
    rw [hpf]

end NLAInterpolationResultPointer
