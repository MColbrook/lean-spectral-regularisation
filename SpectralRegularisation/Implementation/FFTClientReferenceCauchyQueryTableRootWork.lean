module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryTableRootWork; original source SHA256
73491242e7c65f9722e2f87ce073313cd2ab292f3f3725368e7cb96e0a2595ac. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryTableInitializationWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryTableRoot
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree NLAFFTClientReferenceCauchyQueryLayout
open NLAFFTClientReferenceCauchyQueryTableProgram NLAFFTClientReferenceCauchyQueryTableCalls
open NLAFFTClientReferenceCauchyQueryTableData NLAFFTClientReferenceCauchyQueryTableMetadata
open NLAFFTClientReferenceCauchyQueryTableInvariant NLAFFTClientReferenceCauchyQueryTableMemory
open NLAFFTClientReferenceCauchyQueryTableTransitions NLAFFTClientReferenceCauchyQueryTableInitialization

structure Output (radix n k r queries lambda left right B ticks : ℕ) (original final : MachineState) : Prop where
  execution : execute (tableProgram radix) ticks original=some final
  halted : Halted (tableProgram radix) final
  count : final.indices 0=samples r
  size : final.indices 1=k
  table : final.indices 15=B
  valueBase : final.indices 16=evaluationBase n k r B
  frontier : final.indices 17=NLAFFTClientScalarCauchyQueryData.finalEnd radix n r (scratch n k r B)
  peak : final.indices 18=NLAFFTClientScalarCauchyQueryData.finalEnd radix n r (scratch n k r B)
  values : ∀ row,row<k → ∀ column,column<k → ∀ j,j<samples r →
    readComplex final.memory B (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j)=
      value n k r queries lambda left right row column j original.memory
  denominators : ∀ j,j<samples r → readComplex final.memory (p0Base n k r B) j=
    (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex original.memory lambda)).eval
      (readComplex original.memory queries j)
  memory : ∀ x,x<B ∨ NLAFFTClientScalarCauchyQueryData.finalEnd radix n r (scratch n k r B)≤x →
    final.memory x=original.memory x
  indices : ∀ i,43900 ≤ i → final.indices i=original.indices i
  reals : ∀ i,32 ≤ i → final.registers i=original.registers i
  clock : ticks≤NLAFFTClientReferenceCauchyQueryTableProgram.clock radix n k r queries

theorem tableProgram_correct (radix n k r queries lambda left right B : ℕ) (hRadix : 32≤radix)
    (initial : MachineState) (hp : initial.pc=0)
    (hN : initial.indices 43600=n) (hK : initial.indices 43601=k)
    (hR : initial.indices 44000=r) (hQuery : initial.indices 44001=queries)
    (hLambdaArg : initial.indices 43604=lambda) (hLeftArg : initial.indices 43605=left)
    (hRightArg : initial.indices 43606=right) (hBArg : initial.indices 43607=B)
    (hLambda : lambda+2*n≤B) (hLeft : left+2*k*n≤B) (hRight : right+2*n*k≤B)
    (hQueries : queries+2*r≤B)
    (hAway : ∀ j,j<r → ∀ i,i<n → readComplex initial.memory queries j≠readComplex initial.memory lambda i) :
    ∃ ticks final,Output radix n k r queries lambda left right B ticks initial final := by
  obtain ⟨tp,a,ha⟩:=NLAFFTClientReferenceCauchyQueryTablePrefix.prefix_correct radix n k r queries lambda left right B
    hRadix initial hp hN hK hR hQuery hLambdaArg hLeftArg hRightArg hBArg hLambda hQueries hAway
  have hA : Invariant radix n k r queries lambda left right B (0*k) initial a := by
    simpa only [Nat.zero_mul] using prefix_invariant radix n k r queries lambda left right B tp initial a ha
  obtain ⟨tl,b,he,hpcB,hb,hbr,hbc,htl⟩:=
    NLAFFTClientReferenceCauchyQueryTableRowLoop.row_loop radix n k r queries 0 lambda left right B hRadix
      initial a ha.pc hA ha.row ha.column (Nat.zero_le k) hLambda hLeft hRight hQueries hAway
  let c:=prepared radix 10 11 returnAssignments b
  have hFinish : execute (tableProgram radix) 6 b=some c :=
    setup_execution radix 10 11 returnAssignments (by decide) rfl b hpcB
  have hcm : c.memory=b.memory:=prepared_memory radix 10 11 returnAssignments b
  have hcr : c.registers=b.registers:=prepared_reals radix 10 11 returnAssignments b
  have hv:=return_values n k r queries lambda left right B {b with pc:=0}
    (cached_pc n k r queries lambda left right B 0 b hb.cache)
  refine ⟨tp+tl+6,c,?_,program_halted radix c rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [execute_add,execute_add,ha.execution,Option.bind_some,he,Option.bind_some];exact hFinish
  · rw [prepared_index];exact hv.1
  · rw [prepared_index];exact hv.2.1
  · rw [prepared_index];exact hv.2.2.1
  · rw [prepared_index];exact hv.2.2.2.1
  · exact (prepared_high radix 10 11 returnAssignments b 17 (by simp [returnAssignments,destination])).trans hb.frontier
  · rw [prepared_index];exact hv.2.2.2.2.trans hb.frontier
  · intro row hr column hc j hj
    rw [hcm]
    exact hb.completed row hr column hc (rank_lt k row column hr hc) j hj
  · simpa only [hcm] using hb.denominators
  · intro x hx;exact (congrFun hcm x).trans (hb.memory x hx)
  · intro i hi
    exact (setting_high radix 10 11 returnAssignments b
      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) i hi).trans (hb.indices i hi)
  · intro i hi;exact (congrFun hcr i).trans (hb.reals i hi)
  · have htP:=ha.clock
    simp only [Nat.sub_zero] at htl
    dsimp only [samples] at htP
    unfold NLAFFTClientReferenceCauchyQueryTableProgram.clock
    omega

end NLAFFTClientReferenceCauchyQueryTableRoot
