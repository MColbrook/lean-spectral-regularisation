module

/- Attributed higher-client port of ReferenceCauchyPencilTablePrefixWork; original guarded
source SHA256 e261182a7fa115d9a9f4728f60f68cc3c6b36a98c99a8d4c75be89570a9a2b54. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilTableP0StoreWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilTablePrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAReferenceCauchyPencilLayout
open NLAFFTClientReferenceCauchyPencilTableProgram NLAFFTClientReferenceCauchyPencilTableData

structure Output (radix n k lambda left right B ticks : ℕ) (initial final : MachineState) : Prop where
  execution : execute (tableProgram radix) ticks initial=some final
  pc : final.pc=address radix 5
  cache : Cached n k lambda left right B final
  row : final.indices 43602=0
  column : final.indices 43603=0
  frontier : final.indices 17=NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n (scratch n k B)
  denominator : final.indices 42319=NLAFFTClientScalarCauchyEvaluationMetadata.denominatorValuesBase radix n (scratch n k B)
  values : ∀ j,j<samples n → readComplex final.memory (p0Base n k B) j=
    (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex initial.memory lambda)).eval
      (NLAScalarCauchyExternalNodes.point (samples n) j)
  memory : ∀ x,(x<p0Base n k B ∨ p0Base n k B+2*samples n≤x) →
    (x<scratch n k B ∨ NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n (scratch n k B)≤x) →
    final.memory x=initial.memory x
  indices : ∀ i,43900 ≤ i → final.indices i=initial.indices i
  reals : ∀ i,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤NLAFFTClientScalarCauchyEvaluationRoot.clock radix n+12*samples n+82

theorem prefix_correct (radix n k lambda left right B : ℕ) (hRadix : 32≤radix)
    (initial : MachineState) (hp : initial.pc=0)
    (hN : initial.indices 43600=n) (hK : initial.indices 43601=k)
    (hLambda : initial.indices 43604=lambda) (hLeft : initial.indices 43605=left)
    (hRight : initial.indices 43606=right) (hB : initial.indices 43607=B)
    (hBefore : lambda+2*n≤B) (hNorm : ∀ i,i<n → ‖readComplex initial.memory lambda i‖≤2) :
    ∃ ticks final,Output radix n k lambda left right B ticks initial final := by
  obtain ⟨tc,a,hc⟩:=NLAFFTClientReferenceCauchyPencilTableP0Compute.prefix_correct radix n k lambda left right B
    hRadix initial hp hN hK hLambda hLeft hRight hB hBefore hNorm
  have hSep : p0Base n k B+2*samples n≤
      NLAFFTClientScalarCauchyEvaluationMetadata.denominatorValuesBase radix n (scratch n k B) := by
    have hOld:=NLAFFTClientReferenceCauchyPencilScalarEntry.denominator_above_dead_buffer radix n (scratch n k B)
    have hs:=stable_evaluations_before_scratch n k B
    dsimp only [samples] at hs ⊢
    omega
  obtain ⟨ts,b,hs⟩:=NLAFFTClientReferenceCauchyPencilTableP0Store.store_correct radix n k lambda left right B
    (NLAFFTClientScalarCauchyEvaluationMetadata.denominatorValuesBase radix n (scratch n k B)) a hc.pc hc.cache hc.denominator hSep
  refine ⟨tc+ts,b,?_,hs.pc,hs.cache,hs.row.trans hc.row,hs.column.trans hc.column,
    hs.frontier.trans hc.frontier,hs.denominator.trans hc.denominator,?_,?_,?_,?_,by
      have htc:=hc.clock;have hts:=hs.clock;omega⟩
  · rw [execute_add,hc.execution,Option.bind_some];exact hs.execution
  · intro j hj
    exact (hs.values j hj).trans (hc.values j hj)
  · intro x hOut hScratch
    exact (hs.memory x hOut).trans (hc.memory x hScratch)
  · intro i hi
    exact (hs.indices i hi).trans (hc.indices i hi)
  · intro i hi
    exact (hs.reals i hi).trans (hc.reals i hi)

end NLAFFTClientReferenceCauchyPencilTablePrefix
