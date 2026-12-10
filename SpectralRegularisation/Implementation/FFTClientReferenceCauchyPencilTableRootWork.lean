module

/- Attributed higher-client port of ReferenceCauchyPencilTableRootWork; original guarded
source SHA256 1a036e07c2f6fec86f19de5221b853ebafd923557c149840a07028786cffeeae. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilTableInitializationWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilTableRoot
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree NLAReferenceCauchyPencilLayout
open NLAFFTClientReferenceCauchyPencilTableProgram NLAFFTClientReferenceCauchyPencilTableCalls
open NLAFFTClientReferenceCauchyPencilTableData NLAFFTClientReferenceCauchyPencilTableMetadata
open NLAFFTClientReferenceCauchyPencilTableInvariant NLAFFTClientReferenceCauchyPencilTableMemory
open NLAFFTClientReferenceCauchyPencilTableTransitions NLAFFTClientReferenceCauchyPencilTableInitialization

structure Output (radix n k lambda left right B ticks : ℕ) (original final : MachineState) : Prop where
  execution : execute (tableProgram radix) ticks original=some final
  halted : Halted (tableProgram radix) final
  count : final.indices 0=samples n
  size : final.indices 1=k
  table : final.indices 15=B
  valueBase : final.indices 16=evaluationBase n k B
  frontier : final.indices 17=NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n (scratch n k B)
  peak : final.indices 18=NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n (scratch n k B)
  values : ∀ row,row<k → ∀ column,column<k → ∀ j,j<samples n →
    readComplex final.memory B (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j)=
      value n k lambda left right row column j original.memory
  denominators : ∀ j,j<samples n → readComplex final.memory (p0Base n k B) j=
    (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex original.memory lambda)).eval
      (NLAScalarCauchyExternalNodes.point (samples n) j)
  memory : ∀ x,x<B ∨ NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n (scratch n k B)≤x →
    final.memory x=original.memory x
  indices : ∀ i,43900 ≤ i → final.indices i=original.indices i
  reals : ∀ i,32 ≤ i → final.registers i=original.registers i
  clock : ticks≤NLAFFTClientReferenceCauchyPencilTableProgram.clock radix n k

theorem tableProgram_correct (radix n k lambda left right B : ℕ) (hRadix : 32≤radix)
    (initial : MachineState) (hp : initial.pc=0)
    (hN : initial.indices 43600=n) (hK : initial.indices 43601=k)
    (hLambdaArg : initial.indices 43604=lambda) (hLeftArg : initial.indices 43605=left)
    (hRightArg : initial.indices 43606=right) (hBArg : initial.indices 43607=B)
    (hLambda : lambda+2*n≤B) (hLeft : left+2*k*n≤B) (hRight : right+2*n*k≤B)
    (hNorm : ∀ i,i<n → ‖readComplex initial.memory lambda i‖≤2) :
    ∃ ticks final,Output radix n k lambda left right B ticks initial final := by
  obtain ⟨tp,a,ha⟩:=NLAFFTClientReferenceCauchyPencilTablePrefix.prefix_correct radix n k lambda left right B
    hRadix initial hp hN hK hLambdaArg hLeftArg hRightArg hBArg hLambda hNorm
  have hA : Invariant radix n k lambda left right B (0*k) initial a := by
    simpa only [Nat.zero_mul] using prefix_invariant radix n k lambda left right B tp initial a ha
  obtain ⟨tl,b,he,hpcB,hb,hbr,hbc,htl⟩:=
    NLAFFTClientReferenceCauchyPencilTableRowLoop.row_loop radix n k 0 lambda left right B hRadix
      initial a ha.pc hA ha.row ha.column (Nat.zero_le k) hLambda hLeft hRight hNorm
  let c:=prepared radix 10 11 returnAssignments b
  have hFinish : execute (tableProgram radix) 6 b=some c :=
    setup_execution radix 10 11 returnAssignments (by decide) rfl b hpcB
  have hcm : c.memory=b.memory:=prepared_memory radix 10 11 returnAssignments b
  have hcr : c.registers=b.registers:=prepared_reals radix 10 11 returnAssignments b
  have hv:=return_values n k lambda left right B {b with pc:=0}
    (cached_pc n k lambda left right B 0 b hb.cache)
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
    unfold NLAFFTClientReferenceCauchyPencilTableProgram.clock
    omega

end NLAFFTClientReferenceCauchyPencilTableRoot
