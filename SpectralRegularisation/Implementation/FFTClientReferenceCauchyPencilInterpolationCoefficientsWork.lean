module

/- Attributed higher-client port of ReferenceCauchyPencilInterpolationCoefficientsWork;
original guarded source SHA256
306fd8b05372f09401490ddf37ae39ba4400777f5cde2038fd21bc3901c17be9. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilInterpolationNodesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilInterpolationCoefficients
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAReferenceCauchyPencilLayout
open NLAFFTClientReferenceCauchyPencilValuesData (pencilValue)
open NLAFFTClientReferenceCauchyPencilInterpolationProgram NLAFFTClientReferenceCauchyPencilInterpolationCalls
open NLAFFTClientReferenceCauchyPencilInterpolationData NLAFFTClientReferenceCauchyPencilInterpolationMetadata

def resultPolynomial (n k lambda K L R : ℕ) (memory : ℕ→ℝ) : Polynomial ℂ :=
  NLAPolynomialInterpolationAlgebra.interpolant (samples n)
    (NLAScalarCauchyExternalNodes.point (samples n))
    (fun j=>pencilValue n k lambda K L R j memory)

structure PrefixOutput (radix n k lambda K L R B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (interpolationProgram radix) ticks initial=some final
  pc : final.pc=address radix 7
  ready : Ready radix n k B final
  capacity : final.indices 0=samples n
  count : final.indices 1=samples n
  destination : final.indices 17=B
  separate : liveEnd n B≤ final.indices 16
  coefficients : ∀i,i < samples n →
    readComplex final.memory (final.indices 16) i=
      (resultPolynomial n k lambda K L R initial.memory).coeff i
  degree : (resultPolynomial n k lambda K L R initial.memory).degree < (samples n : WithBot ℕ)
  memory : ∀x,x < liveEnd n B ∨ scratchEnd radix n k B≤ x → final.memory x=initial.memory x
  indices : ∀i,49200≤ i → final.indices i=initial.indices i
  reals : ∀i,32≤ i → final.registers i=initial.registers i
  clock : ticks≤ NLAFFTClientReferenceCauchyPencilValuesProgram.clock radix n k+
    NLAFFTClientPolynomialInterpolationExecution.interpolationClock radix (samples n)+9*samples n+38

theorem coefficients_prefix (radix n k lambda K L R B : ℕ) (hRadix : 32≤ radix)
    (s : MachineState) (hp : s.pc=0)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hLambda : lambda+2*n≤ B) (hKs : K+2*k*k≤ B)
    (hLs : L+2*k*n≤ B) (hRs : R+2*n*k≤ B)
    (hNorm : ∀i,i < n → ‖readComplex s.memory lambda i‖≤2) :
    ∃ticks final,PrefixOutput radix n k lambda K L R B ticks s final := by
  obtain ⟨tp,args,hpre⟩:=NLAFFTClientReferenceCauchyPencilInterpolationNodes.nodes_prefix
    radix n k lambda K L R B hRadix s hp hn hk hlambda hK hL hR hB
    hLambda hKs hLs hRs hNorm
  let start : MachineState:={args with pc:=0}
  have hValueSpan : valueBase radix n k B+2*samples n≤ interpolationBase radix n k B := by
    fft_as_aux_lemma =>
      have h:=values_before_nodes radix n k B
      unfold interpolationBase
      omega
  obtain ⟨ti,raw,he,hh,hpc,hBound,hCapacity,hPointer,hCoefficients,hDegree,
      hEvaluation,hNodes,hValues,hMemory,hIndex,hReal⟩:=
    NLAFFTClientPolynomialInterpolationExecution.rootProgram_correct radix (samples n)
      (nodeBase radix n k B) (valueBase radix n k B) (interpolationBase radix n k B)
      hRadix (NLAScalarCauchyExternalNodes.point (samples n))
      (fun j=>pencilValue n k lambda K L R j s.memory)
      (NLAScalarCauchyExternalNodes.range_injective (samples n)) (by rfl) hValueSpan
      start rfl hpre.count hpre.nodesBase hpre.valuesBase hpre.arena hpre.nodes hpre.values
  let done:=callResult radix 5 6 raw
  have hCall : execute (interpolationProgram radix) (ti+1) args=some done := by
    fft_as_aux_lemma =>
      exact (execute_call radix 5 6 (NLAFFTClientPolynomialInterpolationProgram.rootProgram radix)
          (by decide) rfl args raw hpre.pc ti he hh)
  have hReadyRaw : Ready radix n k B raw := by
    fft_as_aux_lemma =>
      exact (ready_high_transfer radix n k B 4040 args raw hpre.ready (by decide) hIndex)
  have hReadyDone:=ready_callResult radix 5 6 n k B raw hReadyRaw
  let final:=prepared radix 6 7 copyAssignments done
  have hCopyArgs:=copy_arguments radix n k B done hReadyDone
  have hSetup : execute (interpolationProgram radix) 6 done=some final := by
    fft_as_aux_lemma =>
      exact (setup_execution radix 6 7 copyAssignments (by decide) rfl done (callResult_pc radix 5 6 raw))
  have hPointerLower : interpolationBase radix n k B≤ raw.indices 3116 := by
    fft_as_aux_lemma =>
      rw [hPointer]
      exact coefficient_pointer_ge radix (samples n) (interpolationBase radix n k B)
  have hLive:=interpolationBase_ge_live radix n k B
  have hCap : samples n≤ raw.indices 3114 := by
    fft_as_aux_lemma =>
      rw [hCapacity]
      have h:=Nat.le_pow_clog (by decide : 1 < (2:ℕ)) (samples n)
      omega
  have hMemFinal : final.memory=raw.memory := by
    fft_as_aux_lemma =>
      exact ((prepared_memory radix 6 7 copyAssignments done).trans (callResult_memory radix 5 6 raw))
  have hSource : final.indices 16=raw.indices 3116 := by
    fft_as_aux_lemma =>
      exact (hCopyArgs.2.2.2.1.trans (congrFun (callResult_indices radix 5 6 raw) 3116))
  have hScratch:=scratchEnd_ge_interpolation radix n k B
  refine ⟨tp+((ti+1)+6),final,?_,prepared_pc radix 6 7 copyAssignments done,hCopyArgs.1,
    hCopyArgs.2.1,hCopyArgs.2.2.1,hCopyArgs.2.2.2.2,?_,?_,hDegree,?_,?_,?_,?_⟩
  · fft_as_aux_lemma =>
      rw [execute_add,hpre.execution,Option.bind_some,execute_add,hCall,Option.bind_some]
      exact hSetup
  · fft_as_aux_lemma =>
      rw [hSource]
      omega
  · fft_as_aux_lemma =>
      intro i hi
      rw [hMemFinal,hSource]
      exact hCoefficients i (by omega)
  · fft_as_aux_lemma =>
      intro x hx
      rw [hMemFinal]
      have hInterp : x < interpolationBase radix n k B ∨ scratchEnd radix n k B≤ x := by
        rcases hx with h|h
        · exact Or.inl (by omega)
        · exact Or.inr h
      have hOld : x < liveEnd n B ∨ interpolationBase radix n k B≤ x := by omega
      exact (hMemory x hInterp).trans (hpre.memory x hOld)
  · fft_as_aux_lemma =>
      intro i hi
      exact (setting_high radix 6 7 copyAssignments done
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) i hi).trans
        ((congrFun (callResult_indices radix 5 6 raw) i).trans
          ((hIndex i (by omega)).trans (hpre.indices i hi)))
  · fft_as_aux_lemma =>
      intro i hi
      exact (congrFun (prepared_reals radix 6 7 copyAssignments done) i).trans
        ((congrFun (callResult_reals radix 5 6 raw) i).trans
          ((hReal i hi).trans (hpre.reals i hi)))
  · fft_as_aux_lemma =>
      have h:=hpre.clock
      omega
  
end NLAFFTClientReferenceCauchyPencilInterpolationCoefficients
