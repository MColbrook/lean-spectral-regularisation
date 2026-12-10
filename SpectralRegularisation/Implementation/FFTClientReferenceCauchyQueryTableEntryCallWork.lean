module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryTableEntryCallWork; original source SHA256
abe56152f03a10b8d7dc4ac91a98ce44b30bbb72b6ceb99fbd374d15f72ed008. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryTableControlWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryTableEntryCall
open NLAPolynomialDegree
open DeterministicSpectralRegularisation NLAFFTClientReferenceCauchyQueryTableProgram
open NLAFFTClientReferenceCauchyQueryTableCalls NLAFFTClientReferenceCauchyQueryTableData

theorem cached_of_entry (radix n k r queries row column lambda left right B ticks : ℕ)
    (initial raw : MachineState) (h : Cached n k r queries lambda left right B initial)
    (o : NLAFFTClientReferenceCauchyQueryScalarEntry.RootOutput radix n k r row column lambda left right B ticks
      {initial with pc:=0} raw) :
    Cached n k r queries lambda left right B (callResult radix 7 8 raw) := by
  let g:=o.geometry
  exact ⟨g.nArg,g.kArg,g.lambdaArg,g.leftArg,g.rightArg,g.baseArg,g.samplesArg,
    g.gatherLeftArg,g.gatherRightArg,g.scratchArg,g.squareArg,g.p0Arg,g.evaluationArg,
    g.zero,g.one,g.two,(o.indices 43800 (by decide)).trans h.loopOne,
    (o.indices 43801 (by decide)).trans h.loopZero,
    (o.indices 44000 (by decide)).trans h.rawCountArg,(o.indices 44001 (by decide)).trans h.queryArg⟩

theorem entry_call (radix n k r queries row column lambda left right B : ℕ) (hRadix : 32≤radix)
    (initial : MachineState) (hp : initial.pc=address radix 7)
    (h : Cached n k r queries lambda left right B initial)
    (hRowArg : initial.indices 43602=row) (hColArg : initial.indices 43603=column)
    (hRow : row<k) (hCol : column<k)
    (hLambda : lambda+2*n≤B) (hLeft : left+2*k*n≤B) (hRight : right+2*n*k≤B)
    (hQueries : queries+2*r≤B)
    (hAway : ∀ j,j<r → ∀ i,i<n → readComplex initial.memory queries j≠readComplex initial.memory lambda i) :
    ∃ ticks raw,
      NLAFFTClientReferenceCauchyQueryScalarEntry.RootOutput radix n k r row column lambda left right B ticks
        {initial with pc:=0} raw ∧
      execute (tableProgram radix) (ticks+1) initial=some (callResult radix 7 8 raw) ∧
      Cached n k r queries lambda left right B (callResult radix 7 8 raw) := by
  obtain ⟨ticks,raw,o⟩:=NLAFFTClientReferenceCauchyQueryScalarEntry.scalarEntryProgram_correct
    radix n k r row column lambda left right B hRadix {initial with pc:=0} rfl
    h.nArg h.kArg h.rawCountArg hRowArg hColArg h.lambdaArg h.leftArg h.rightArg h.baseArg
    hRow hCol hLambda hLeft hRight (by rw [h.queryArg];exact hQueries) (by
      simpa only [h.queryArg] using hAway)
  exact ⟨ticks,raw,o,execute_call radix 7 8 _ (by decide) rfl initial raw hp ticks o.execution o.halted,
    cached_of_entry radix n k r queries row column lambda left right B ticks initial raw h o⟩

end NLAFFTClientReferenceCauchyQueryTableEntryCall
