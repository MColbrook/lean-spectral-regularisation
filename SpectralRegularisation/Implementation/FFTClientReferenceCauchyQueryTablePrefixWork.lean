module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryTablePrefixWork; original source SHA256
d9ec4db3d107d2e89a0498d8f9f1897a296bea740f9993a40107bdee19f8e58c. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryTableP0StoreWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryTablePrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientReferenceCauchyQueryLayout
open NLAFFTClientReferenceCauchyQueryTableProgram NLAFFTClientReferenceCauchyQueryTableData

structure Output (radix n k r queries lambda left right B ticks : ℕ) (initial final : MachineState) : Prop where
  execution : execute (tableProgram radix) ticks initial=some final
  pc : final.pc=address radix 5
  cache : Cached n k r queries lambda left right B final
  row : final.indices 43602=0
  column : final.indices 43603=0
  frontier : final.indices 17=NLAFFTClientScalarCauchyQueryData.finalEnd radix n r (scratch n k r B)
  denominator : final.indices 42319=NLAFFTClientScalarCauchyQueryData.denominatorValuesBase radix n r (scratch n k r B)
  values : ∀ j,j<samples r → readComplex final.memory (p0Base n k r B) j=
    (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex initial.memory lambda)).eval
      (readComplex initial.memory queries j)
  memory : ∀ x,(x<p0Base n k r B ∨ p0Base n k r B+2*samples r≤x) →
    (x<scratch n k r B ∨ NLAFFTClientScalarCauchyQueryData.finalEnd radix n r (scratch n k r B)≤x) →
    final.memory x=initial.memory x
  indices : ∀ i,43900 ≤ i → final.indices i=initial.indices i
  reals : ∀ i,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤NLAFFTClientScalarCauchyQueryRoot.clock radix n r+12*samples r+84

theorem prefix_correct (radix n k r queries lambda left right B : ℕ) (hRadix : 32≤radix)
    (initial : MachineState) (hp : initial.pc=0)
    (hN : initial.indices 43600=n) (hK : initial.indices 43601=k)
    (hR : initial.indices 44000=r) (hQuery : initial.indices 44001=queries)
    (hLambda : initial.indices 43604=lambda) (hLeft : initial.indices 43605=left)
    (hRight : initial.indices 43606=right) (hB : initial.indices 43607=B)
    (hBefore : lambda+2*n≤B) (hQueries : queries+2*r≤B)
    (hAway : ∀ j,j<r → ∀ i,i<n → readComplex initial.memory queries j≠readComplex initial.memory lambda i) :
    ∃ ticks final,Output radix n k r queries lambda left right B ticks initial final := by
  obtain ⟨tc,a,hc⟩:=NLAFFTClientReferenceCauchyQueryTableP0Compute.prefix_correct radix n k r queries lambda left right B
    hRadix initial hp hN hK hR hQuery hLambda hLeft hRight hB hBefore hQueries hAway
  have hSep : p0Base n k r B+2*samples r≤
      NLAFFTClientScalarCauchyQueryData.denominatorValuesBase radix n r (scratch n k r B) := by
    have hOld:=NLAFFTClientReferenceCauchyQueryScalarEntry.denominator_above_dead_buffer radix n r (scratch n k r B)
    have hs:=stable_evaluations_before_scratch n k r B
    dsimp only [samples] at hs ⊢
    omega
  obtain ⟨ts,b,hs⟩:=NLAFFTClientReferenceCauchyQueryTableP0Store.store_correct radix n k r queries lambda left right B
    (NLAFFTClientScalarCauchyQueryData.denominatorValuesBase radix n r (scratch n k r B)) a hc.pc hc.cache hc.denominator hSep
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

end NLAFFTClientReferenceCauchyQueryTablePrefix
