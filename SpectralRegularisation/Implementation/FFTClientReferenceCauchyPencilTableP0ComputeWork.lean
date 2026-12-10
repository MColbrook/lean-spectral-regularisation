module

/- Attributed higher-client port of ReferenceCauchyPencilTableP0ComputeWork; original
guarded source SHA256 e7c2ce999efbf5fe578c0dd78512bd474b8f5feb0b1c7d2e1b015e99d1ef29f9.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilTableMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilTableP0Compute
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree NLAReferenceCauchyPencilLayout
open NLAFFTClientReferenceCauchyPencilTableProgram NLAFFTClientReferenceCauchyPencilTableCalls
open NLAFFTClientReferenceCauchyPencilTableData NLAFFTClientReferenceCauchyPencilTableMetadata

structure Output (radix n k lambda left right B ticks : ℕ) (initial final : MachineState) : Prop where
  execution : execute (tableProgram radix) ticks initial=some final
  pc : final.pc=address radix 3
  cache : Cached n k lambda left right B final
  row : final.indices 43602=0
  column : final.indices 43603=0
  frontier : final.indices 17=NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n (scratch n k B)
  denominator : final.indices 42319=NLAFFTClientScalarCauchyEvaluationMetadata.denominatorValuesBase radix n (scratch n k B)
  values : ∀ j,j<n+1 →
    readComplex final.memory (NLAFFTClientScalarCauchyEvaluationMetadata.denominatorValuesBase radix n (scratch n k B)) j=
      (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex initial.memory lambda)).eval
        (NLAScalarCauchyExternalNodes.point (n+1) j)
  memory : ∀ x,x<scratch n k B ∨ NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n (scratch n k B)≤x →
    final.memory x=initial.memory x
  indices : ∀ i,43900 ≤ i → final.indices i=initial.indices i
  reals : ∀ i,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤NLAFFTClientScalarCauchyEvaluationRoot.clock radix n+33

theorem prefix_correct (radix n k lambda left right B : ℕ) (hRadix : 32≤radix)
    (initial : MachineState) (hp : initial.pc=0)
    (hN : initial.indices 43600=n) (hK : initial.indices 43601=k)
    (hLambda : initial.indices 43604=lambda) (hLeft : initial.indices 43605=left)
    (hRight : initial.indices 43606=right) (hB : initial.indices 43607=B)
    (hBefore : lambda+2*n≤B) (hNorm : ∀ i,i<n → ‖readComplex initial.memory lambda i‖≤2) :
    ∃ ticks final,Output radix n k lambda left right B ticks initial final := by
  let u:=prepared radix 0 1 headerAssignments initial
  have hUExec : execute (tableProgram radix) 26 initial=some u := by
    simpa only [header_length] using setup_execution radix 0 1 headerAssignments (by decide) rfl initial
      (by simpa only [address,List.take_zero,List.sum_nil] using hp)
  have hU : Cached n k lambda left right B u := by
    apply cached_transfer n k lambda left right B (run headerAssignments {initial with pc:=0}) u
      (header_values n k lambda left right B {initial with pc:=0} hN hK hLambda hLeft hRight hB)
    intro i _
    exact prepared_index radix 0 1 headerAssignments initial i
  have hURow : u.indices 43602=0 := by
    rw [prepared_index];exact (header_counters {initial with pc:=0}).1
  have hUCol : u.indices 43603=0 := by
    rw [prepared_index];exact (header_counters {initial with pc:=0}).2
  have hUMemory : u.memory=initial.memory:=prepared_memory radix 0 1 headerAssignments initial
  have hUReals : u.registers=initial.registers:=prepared_reals radix 0 1 headerAssignments initial
  let v:=prepared radix 1 2 denominatorAssignments u
  have hVExec : execute (tableProgram radix) 6 u=some v := by
    simpa only [denominator_length] using setup_execution radix 1 2 denominatorAssignments (by decide) rfl u rfl
  have hV : Cached n k lambda left right B v:=cached_prepared radix 1 2 n k lambda left right B u hU
    denominatorAssignments (Or.inl rfl)
  have hVMemory : v.memory=initial.memory:=(prepared_memory radix 1 2 denominatorAssignments u).trans hUMemory
  have hVReals : v.registers=initial.registers:=(prepared_reals radix 1 2 denominatorAssignments u).trans hUReals
  have hU0 : Cached n k lambda left right B {u with pc:=0}:=
    cached_transfer n k lambda left right B u _ hU (fun _ _=>rfl)
  have hRunInput:=denominator_values n k lambda left right B {u with pc:=0} hU0
  have hInput : NLAFFTClientScalarCauchyNumeratorSetup.Inputs n lambda lambda lambda (scratch n k B) {v with pc:=0} := by
    constructor
    · rw [prepared_index];exact hRunInput.count
    · rw [prepared_index];exact hRunInput.nodes
    · rw [prepared_index];exact hRunInput.left
    · rw [prepared_index];exact hRunInput.right
    · rw [prepared_index];exact hRunInput.arena
  have hSourceBefore : lambda+2*n≤scratch n k B := by
    have hs:=NLAFFTClientReferenceCauchyPencilScalarEntry.matrix_span_before_scratch n k B
    omega
  obtain ⟨tc,raw,hRun,hHalt,_hPc,hClock,_hCount,_hOut,hEnd,hD,_hLower,_hSums,hValues,hMemory,hIndex,hReal⟩:=
    NLAFFTClientScalarCauchyEvaluationRoot.rootProgram_correct radix n lambda lambda lambda (scratch n k B) hRadix
      (readComplex initial.memory lambda) (readComplex initial.memory lambda) (readComplex initial.memory lambda)
      hNorm {v with pc:=0} rfl hInput hSourceBefore hSourceBefore hSourceBefore
      (by intro i _;change readComplex v.memory lambda i=_;rw [hVMemory])
      (by intro i _;change readComplex v.memory lambda i=_;rw [hVMemory])
      (by intro i _;change readComplex v.memory lambda i=_;rw [hVMemory])
  let final:=callResult radix 2 3 raw
  have hCall : execute (tableProgram radix) (tc+1) v=some final :=
    execute_call radix 2 3 (NLAFFTClientScalarCauchyEvaluationProgram.rootProgram radix) (by decide) rfl v raw rfl tc hRun hHalt
  have hFinal : Cached n k lambda left right B final := by
    apply cached_high_transfer n k lambda left right B v final hV
    intro i hi
    exact hIndex i (by omega)
  refine ⟨26+(6+(tc+1)),final,?_,rfl,hFinal,?_,?_,hEnd,hD,hValues,?_,?_,?_,by omega⟩
  · rw [execute_add,hUExec,Option.bind_some,execute_add,hVExec,Option.bind_some];exact hCall
  · exact (hIndex 43602 (by decide)).trans
      ((argument_high radix 1 2 denominatorAssignments u (Or.inl rfl) 43602 (by decide)).trans hURow)
  · exact (hIndex 43603 (by decide)).trans
      ((argument_high radix 1 2 denominatorAssignments u (Or.inl rfl) 43603 (by decide)).trans hUCol)
  · intro x hx
    exact (hMemory x hx).trans (congrFun hVMemory x)
  · intro i hi
    exact (hIndex i (by omega)).trans
      ((setting_high radix 1 2 denominatorAssignments u (Or.inr (Or.inl rfl)) i hi).trans
        (setting_high radix 0 1 headerAssignments initial (Or.inl rfl) i hi))
  · intro i hi
    exact (hReal i hi).trans (congrFun hVReals i)

end NLAFFTClientReferenceCauchyPencilTableP0Compute
