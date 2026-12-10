module

/- Attributed higher-client port of ReferenceCauchyPencilTableBodyWork; original guarded
source SHA256 37c742386c5b7a22d2dfac7176215d1437dd8e51acda421cdcb6849774aee0d3. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilTableInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilTableBody
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAReferenceCauchyPencilLayout
open NLAFFTClientReferenceCauchyPencilTableProgram NLAFFTClientReferenceCauchyPencilTableCalls
open NLAFFTClientReferenceCauchyPencilTableData NLAFFTClientReferenceCauchyPencilTableEntryCall
open NLAFFTClientReferenceCauchyPencilTableInvariant NLAFFTClientReferenceCauchyPencilTableMemory

theorem entry_execute (radix n k row column lambda left right B : ℕ) (hRadix : 32≤radix)
    (original s : MachineState) (hp : s.pc=address radix 7)
    (h : Invariant radix n k lambda left right B (row*k+column) original s)
    (hRow : s.indices 43602=row) (hCol : s.indices 43603=column)
    (hr : row<k) (hc : column<k)
    (hLambda : lambda+2*n≤B) (hLeft : left+2*k*n≤B) (hRight : right+2*n*k≤B)
    (hNorm : ∀ i,i<n → ‖readComplex original.memory lambda i‖≤2) :
    ∃ ticks t,execute (tableProgram radix) ticks s=some t ∧ t.pc=address radix 8 ∧
      Invariant radix n k lambda left right B (row*k+column+1) original t ∧
      t.indices 43602=row ∧ t.indices 43603=column ∧
      ticks≤NLAFFTClientReferenceCauchyPencilScalarEntry.clock radix n+1 := by
  have hn : ∀ i,i<n → ‖readComplex s.memory lambda i‖≤2 := by
    intro i hi
    rw [source_complex radix n k lambda left right B (row*k+column) lambda i original s h (by omega)]
    exact hNorm i hi
  obtain ⟨tc,raw,o,he,hCache⟩:=entry_call radix n k row column lambda left right B hRadix
    s hp h.cache hRow hCol hr hc hLambda hLeft hRight hn
  let t:=callResult radix 7 8 raw
  have ht : Invariant radix n k lambda left right B (row*k+column+1) original t := by
    refine ⟨hCache,o.frontier,?_,?_,?_,?_,?_⟩
    · intro r hR c hC hRank j hj
      by_cases hold : r*k+c<row*k+column
      · have hv:=old_entry_unchanged radix n k row column lambda left right B tc (r*k+c) j
          {s with pc:=0} raw o hr hc hold hj
        rw [←flat_entry k r c j] at hv
        exact hv.trans (h.completed r hR c hC hold j hj)
      · have heq : r*k+c=row*k+column := by omega
        obtain ⟨rfl,rfl⟩:=pair_unique k r c row column hR hC hr hc heq
        exact (o.values j (by simpa only [samples] using hj)).trans
          (value_transfer radix n k lambda left right B (r*k+c) r c j original s h hR hC
            hLambda hLeft hRight)
    · intro j hj
      exact (p0_unchanged radix n k row column lambda left right B tc j
        {s with pc:=0} raw o hr hc hj).trans (h.denominators j hj)
    · intro x hx
      exact (o.memory x hx).trans (h.memory x hx)
    · intro i hi
      exact (o.indices i (by omega)).trans (h.indices i hi)
    · intro i hi
      exact (o.reals i hi).trans (h.reals i hi)
  exact ⟨tc+1,t,he,rfl,ht,o.geometry.rowArg,o.geometry.columnArg,by have hh:=o.clock;omega⟩

end NLAFFTClientReferenceCauchyPencilTableBody
