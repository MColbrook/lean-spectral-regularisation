module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryTableBodyWork; original source SHA256
dbf182adaeadb2de6fbe21e00cdfa2c2d4f34e46a129dc7c9c4d7e250f9a9a80. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryTableInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryTableBody
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientReferenceCauchyQueryLayout
open NLAFFTClientReferenceCauchyQueryTableProgram NLAFFTClientReferenceCauchyQueryTableCalls
open NLAFFTClientReferenceCauchyQueryTableData NLAFFTClientReferenceCauchyQueryTableEntryCall
open NLAFFTClientReferenceCauchyQueryTableInvariant NLAFFTClientReferenceCauchyQueryTableMemory

theorem entry_execute (radix n k r queries row column lambda left right B : ℕ) (hRadix : 32≤radix)
    (original s : MachineState) (hp : s.pc=address radix 7)
    (h : Invariant radix n k r queries lambda left right B (row*k+column) original s)
    (hRow : s.indices 43602=row) (hCol : s.indices 43603=column)
    (hr : row<k) (hc : column<k)
    (hLambda : lambda+2*n≤B) (hLeft : left+2*k*n≤B) (hRight : right+2*n*k≤B)
    (hQueries : queries+2*r≤B)
    (hAway : ∀ j,j<r → ∀ i,i<n → readComplex original.memory queries j≠readComplex original.memory lambda i) :
    ∃ ticks t,execute (tableProgram radix) ticks s=some t ∧ t.pc=address radix 8 ∧
      Invariant radix n k r queries lambda left right B (row*k+column+1) original t ∧
      t.indices 43602=row ∧ t.indices 43603=column ∧
      ticks≤NLAFFTClientReferenceCauchyQueryScalarEntry.clock radix n r+1 := by
  have hn : ∀ j,j<r → ∀ i,i<n → readComplex s.memory queries j≠readComplex s.memory lambda i := by
    intro j hj i hi
    rw [source_complex radix n k r queries lambda left right B (row*k+column) queries j original s h (by omega),
      source_complex radix n k r queries lambda left right B (row*k+column) lambda i original s h (by omega)]
    exact hAway j hj i hi
  obtain ⟨tc,raw,o,he,hCache⟩:=entry_call radix n k r queries row column lambda left right B hRadix
    s hp h.cache hRow hCol hr hc hLambda hLeft hRight hQueries hn
  let t:=callResult radix 7 8 raw
  have ht : Invariant radix n k r queries lambda left right B (row*k+column+1) original t := by
    refine ⟨hCache,o.frontier,?_,?_,?_,?_,?_⟩
    · intro otherRow hOtherRow otherColumn hOtherColumn hRank j hj
      by_cases hold : otherRow*k+otherColumn<row*k+column
      · have hv:=old_entry_unchanged radix n k r queries row column lambda left right B tc (otherRow*k+otherColumn) j
          {s with pc:=0} raw o hr hc hold hj
        rw [←flat_entry k otherRow otherColumn j] at hv
        exact hv.trans (h.completed otherRow hOtherRow otherColumn hOtherColumn hold j hj)
      · have heq : otherRow*k+otherColumn=row*k+column := by omega
        obtain ⟨rfl,rfl⟩:=pair_unique k otherRow otherColumn row column hOtherRow hOtherColumn hr hc heq
        have hv:=o.values j (by simpa only [samples] using hj)
        simp only [h.cache.queryArg] at hv
        exact hv.trans (value_transfer radix n k r queries lambda left right B (otherRow*k+otherColumn) otherRow otherColumn
          j original s h hOtherRow hOtherColumn hLambda hLeft hRight hQueries (by simpa only [samples] using hj))
    · intro j hj
      exact (p0_unchanged radix n k r queries row column lambda left right B tc j
        {s with pc:=0} raw o hr hc hj).trans (h.denominators j hj)
    · intro x hx
      exact (o.memory x hx).trans (h.memory x hx)
    · intro i hi
      exact (o.indices i (by omega)).trans (h.indices i hi)
    · intro i hi
      exact (o.reals i hi).trans (h.reals i hi)
  exact ⟨tc+1,t,he,rfl,ht,o.geometry.rowArg,o.geometry.columnArg,by have hh:=o.clock;omega⟩

end NLAFFTClientReferenceCauchyQueryTableBody
