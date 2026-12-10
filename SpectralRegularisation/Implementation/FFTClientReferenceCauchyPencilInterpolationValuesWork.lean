module

/- Attributed higher-client port of ReferenceCauchyPencilInterpolationValuesWork; original
guarded source SHA256 bc094a633a775dee2618a16c1b4cdd06cd0b25cc0373c85175328b30b8ecd08b.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilInterpolationMetadataWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilValuesRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilInterpolationValues
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAReferenceCauchyPencilLayout
open NLAFFTClientReferenceCauchyPencilValuesData (pencilValue)
open NLAFFTClientReferenceCauchyPencilInterpolationProgram NLAFFTClientReferenceCauchyPencilInterpolationCalls
open NLAFFTClientReferenceCauchyPencilInterpolationData NLAFFTClientReferenceCauchyPencilInterpolationMetadata

structure PrefixOutput (radix n k lambda K L R B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (interpolationProgram radix) ticks initial=some final
  pc : final.pc=address radix 2
  cache : Cached n k B final
  count : final.indices 0=samples n
  size : final.indices 1=k
  valuesBase : final.indices 15=valueBase radix n k B
  frontier : final.indices 17=nodeBase radix n k B
  values : ∀j,j < samples n →
    readComplex final.memory (valueBase radix n k B) j=
      pencilValue n k lambda K L R j initial.memory
  memory : ∀x,x < liveEnd n B ∨ nodeBase radix n k B≤x → final.memory x=initial.memory x
  indices : ∀i,49200≤ i → final.indices i=initial.indices i
  reals : ∀i,32≤ i → final.registers i=initial.registers i
  clock : ticks≤NLAFFTClientReferenceCauchyPencilValuesProgram.clock radix n k+12

theorem values_prefix (radix n k lambda K L R B : ℕ) (hRadix : 32≤radix)
    (s : MachineState) (hp : s.pc=0)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hLambda : lambda+2*n≤B) (hKs : K+2*k*k≤B)
    (hLs : L+2*k*n≤B) (hRs : R+2*n*k≤B)
    (hNorm : ∀i,i < n → ‖readComplex s.memory lambda i‖≤2) :
    ∃ticks final,PrefixOutput radix n k lambda K L R B ticks s final := by
  let reserved:=prepared radix 0 1 reserveAssignments s
  have hReserve : execute (interpolationProgram radix) 11 s=some reserved :=
    setup_execution radix 0 1 reserveAssignments (by decide) rfl s
      (by simpa [address] using hp)
  have hc:=reserved_cache radix n k B s hn hk hB
  have hMem : reserved.memory=s.memory:=prepared_memory radix 0 1 reserveAssignments s
  have hn' : reserved.indices 47600=n :=
    (reserve_raw radix s 47600 (by decide) (by decide)).trans hn
  have hk' : reserved.indices 47601=k :=
    (reserve_raw radix s 47601 (by decide) (by decide)).trans hk
  have hlambda' : reserved.indices 47602=lambda :=
    (reserve_raw radix s 47602 (by decide) (by decide)).trans hlambda
  have hK' : reserved.indices 47603=K :=
    (reserve_raw radix s 47603 (by decide) (by decide)).trans hK
  have hL' : reserved.indices 47604=L :=
    (reserve_raw radix s 47604 (by decide) (by decide)).trans hL
  have hR' : reserved.indices 47605=R :=
    (reserve_raw radix s 47605 (by decide) (by decide)).trans hR
  have hB' : reserved.indices 47606=liveEnd n B:=reserved_arena radix n k B s hn hB
  have hBLive:=liveEnd_ge n B
  have hNorm' : ∀i,i < n → ‖readComplex reserved.memory lambda i‖≤2 := by
    simpa only [hMem] using hNorm
  let start : MachineState:={reserved with pc:=0}
  obtain ⟨tv,res,ht⟩:=NLAFFTClientReferenceCauchyPencilValuesRoot.valuesProgram_correct
    radix n k lambda K L R (liveEnd n B) hRadix start rfl
    hn' hk' hlambda' hK' hL' hR' hB'
    (by omega) (by omega) (by omega) (by omega) hNorm'
  let final:=callResult radix 1 2 res
  have hCall : execute (interpolationProgram radix) (tv+1) reserved=some final :=
    execute_call radix 1 2 (NLAFFTClientReferenceCauchyPencilValuesProgram.valuesProgram radix)
      (by decide) rfl reserved res (prepared_pc radix 0 1 reserveAssignments s)
      tv ht.execution ht.halted
  have hcRes : Cached n k B res :=
    cached_high_transfer n k B 48800 reserved res hc (by decide) ht.indices
  have hcFinal:=cached_callResult radix 1 2 n k B res hcRes
  have hMemFinal : final.memory=res.memory:=callResult_memory radix 1 2 res
  refine ⟨11+(tv+1),final,?_,callResult_pc radix 1 2 res,hcFinal,
    ht.count,ht.size,ht.output,ht.frontier,?_,?_,?_,?_,?_⟩
  · rw [execute_add,hReserve,Option.bind_some]
    exact hCall
  · intro j hj
    rw [hMemFinal,valueBase,ht.values j hj,hMem]
  · intro x hx
    rw [hMemFinal]
    exact (ht.memory x hx).trans (congrFun hMem x)
  · intro i hi
    exact (ht.indices i (by omega)).trans
      (setting_high radix 0 1 reserveAssignments s (Or.inl rfl) i hi)
  · intro i hi
    exact (ht.reals i hi).trans
      (congrFun (prepared_reals radix 0 1 reserveAssignments s) i)
  · have h:=ht.clock
    omega

end NLAFFTClientReferenceCauchyPencilInterpolationValues
