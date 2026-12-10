module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryTableP0ComputeWork; original source SHA256
a5882c7d2cc7212d47bf238e18feb41954c1afd4460b5fe4af3f52d96316398f. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryTableMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryTableP0Compute
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree NLAFFTClientReferenceCauchyQueryLayout
open NLAFFTClientReferenceCauchyQueryTableProgram NLAFFTClientReferenceCauchyQueryTableCalls
open NLAFFTClientReferenceCauchyQueryTableData NLAFFTClientReferenceCauchyQueryTableMetadata

structure Output (radix n k r queries lambda left right B ticks : ℕ) (initial final : MachineState) : Prop where
  execution : execute (tableProgram radix) ticks initial=some final
  pc : final.pc=address radix 3
  cache : Cached n k r queries lambda left right B final
  row : final.indices 43602=0
  column : final.indices 43603=0
  frontier : final.indices 17=NLAFFTClientScalarCauchyQueryData.finalEnd radix n r (scratch n k r B)
  denominator : final.indices 42319=NLAFFTClientScalarCauchyQueryData.denominatorValuesBase radix n r (scratch n k r B)
  values : ∀ j,j<r →
    readComplex final.memory (NLAFFTClientScalarCauchyQueryData.denominatorValuesBase radix n r (scratch n k r B)) j=
      (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex initial.memory lambda)).eval
        (readComplex initial.memory queries j)
  memory : ∀ x,x<scratch n k r B ∨ NLAFFTClientScalarCauchyQueryData.finalEnd radix n r (scratch n k r B)≤x →
    final.memory x=initial.memory x
  indices : ∀ i,43900 ≤ i → final.indices i=initial.indices i
  reals : ∀ i,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤NLAFFTClientScalarCauchyQueryRoot.clock radix n r+35

theorem prefix_correct (radix n k r queries lambda left right B : ℕ) (hRadix : 32≤radix)
    (initial : MachineState) (hp : initial.pc=0)
    (hN : initial.indices 43600=n) (hK : initial.indices 43601=k)
    (hR : initial.indices 44000=r) (hQuery : initial.indices 44001=queries)
    (hLambda : initial.indices 43604=lambda) (hLeft : initial.indices 43605=left)
    (hRight : initial.indices 43606=right) (hB : initial.indices 43607=B)
    (hBefore : lambda+2*n≤B) (hQueries : queries+2*r≤B)
    (hAway : ∀ j,j<r → ∀ i,i<n → readComplex initial.memory queries j≠readComplex initial.memory lambda i) :
    ∃ ticks final,Output radix n k r queries lambda left right B ticks initial final := by
  let u:=prepared radix 0 1 headerAssignments initial
  have hUExec : execute (tableProgram radix) 26 initial=some u := by
    simpa only [header_length] using setup_execution radix 0 1 headerAssignments (by decide) rfl initial
      (by simpa only [address,List.take_zero,List.sum_nil] using hp)
  have hU : Cached n k r queries lambda left right B u := by
    apply cached_transfer n k r queries lambda left right B (run headerAssignments {initial with pc:=0}) u
      (header_values n k r queries lambda left right B {initial with pc:=0} hN hK hLambda hLeft hRight hB hR hQuery)
    intro i _
    exact prepared_index radix 0 1 headerAssignments initial i
  have hURow : u.indices 43602=0 := by
    rw [prepared_index];exact (header_counters {initial with pc:=0}).1
  have hUCol : u.indices 43603=0 := by
    rw [prepared_index];exact (header_counters {initial with pc:=0}).2
  have hUMemory : u.memory=initial.memory:=prepared_memory radix 0 1 headerAssignments initial
  have hUReals : u.registers=initial.registers:=prepared_reals radix 0 1 headerAssignments initial
  let v:=prepared radix 1 2 denominatorAssignments u
  have hVExec : execute (tableProgram radix) 8 u=some v := by
    simpa only [denominator_length] using setup_execution radix 1 2 denominatorAssignments (by decide) rfl u rfl
  have hV : Cached n k r queries lambda left right B v:=cached_prepared radix 1 2 n k r queries lambda left right B u hU
    denominatorAssignments (Or.inl rfl)
  have hVMemory : v.memory=initial.memory:=(prepared_memory radix 1 2 denominatorAssignments u).trans hUMemory
  have hVReals : v.registers=initial.registers:=(prepared_reals radix 1 2 denominatorAssignments u).trans hUReals
  have hU0 : Cached n k r queries lambda left right B {u with pc:=0}:=
    cached_transfer n k r queries lambda left right B u _ hU (fun _ _=>rfl)
  have hRunInput:=denominator_values n k r queries lambda left right B {u with pc:=0} hU0
  have hInput : NLAFFTClientScalarCauchyNumeratorSetup.Inputs n lambda lambda lambda (scratch n k r B) {v with pc:=0} := by
    constructor
    · rw [prepared_index];exact hRunInput.count
    · rw [prepared_index];exact hRunInput.nodes
    · rw [prepared_index];exact hRunInput.left
    · rw [prepared_index];exact hRunInput.right
    · rw [prepared_index];exact hRunInput.arena
  have hSourceBefore : lambda+2*n≤scratch n k r B := by
    have hs:=NLAFFTClientReferenceCauchyQueryScalarEntry.matrix_span_before_scratch n k r B
    omega
  have hQueryBefore : queries+2*r≤scratch n k r B := by
    have hs:=NLAFFTClientReferenceCauchyQueryScalarEntry.matrix_span_before_scratch n k r B
    omega
  have hCount : v.indices 42105=r := by
    simp [v,prepared,callResult,NLAToomDFSController.jumpState,relocateState,run,
      denominatorAssignments,applyAssignment,destination,value,hU.samplesArg,hU.loopZero,samples]
  have hQueryPointer : v.indices 42106=queries := by
    simp [v,prepared,callResult,NLAToomDFSController.jumpState,relocateState,run,
      denominatorAssignments,applyAssignment,destination,value,hU.queryArg,hU.loopZero]
  obtain ⟨tc,raw,hRun,hHalt,_hPc,hClock,_hCount,_hOut,hEnd,hD,_hLower,_hSums,hValues,hMemory,hIndex,hReal⟩:=
    NLAFFTClientScalarCauchyQueryRoot.rootProgram_correct radix n r lambda lambda lambda queries (scratch n k r B) hRadix
      (readComplex initial.memory lambda) (readComplex initial.memory lambda) (readComplex initial.memory lambda)
      (readComplex initial.memory queries) hAway {v with pc:=0} rfl hInput hCount hQueryPointer
      hSourceBefore hSourceBefore hSourceBefore hQueryBefore
      (by intro i _;change readComplex v.memory lambda i=_;rw [hVMemory])
      (by intro i _;change readComplex v.memory lambda i=_;rw [hVMemory])
      (by intro i _;change readComplex v.memory lambda i=_;rw [hVMemory])
      (by intro j _;change readComplex v.memory queries j=_;rw [hVMemory])
  let final:=callResult radix 2 3 raw
  have hCall : execute (tableProgram radix) (tc+1) v=some final :=
    execute_call radix 2 3 (NLAFFTClientScalarCauchyQueryProgram.rootProgram radix) (by decide) rfl v raw rfl tc hRun hHalt
  have hFinal : Cached n k r queries lambda left right B final := by
    apply cached_high_transfer n k r queries lambda left right B v final hV
    intro i hi
    exact hIndex i (by omega)
  refine ⟨26+(8+(tc+1)),final,?_,rfl,hFinal,?_,?_,hEnd,hD,hValues,?_,?_,?_,by omega⟩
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

end NLAFFTClientReferenceCauchyQueryTableP0Compute
