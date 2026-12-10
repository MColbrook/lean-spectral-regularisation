module

/- Attributed higher-client port of ReferenceCauchyPencilInterpolationRootWork; original
guarded source SHA256 dab69c101fd2fbe8a8e0c98b093d3af9a2c1c3cb796bc166b2c32af688e20a2f.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilInterpolationCoefficientsWork

@[expose] public section

/- Nat17/18 return the live coefficient boundary and reusable scratch start.
   The full scratch frame is stated separately by scratchEnd. -/
noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilInterpolationRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAReferenceCauchyPencilLayout
open NLAFFTClientReferenceCauchyPencilInterpolationCoefficients (resultPolynomial)
open NLAFFTClientReferenceCauchyPencilInterpolationProgram NLAFFTClientReferenceCauchyPencilInterpolationCalls
open NLAFFTClientReferenceCauchyPencilInterpolationData NLAFFTClientReferenceCauchyPencilInterpolationMetadata

structure Output (radix n k lambda K L R B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (interpolationProgram radix) ticks initial=some final
  halted : Halted (interpolationProgram radix) final
  count : final.indices 0=samples n
  size : final.indices 1=k
  output : final.indices 15=B
  outputEnd : final.indices 16=liveEnd n B
  liveFrontier : final.indices 17=liveEnd n B
  scratchStart : final.indices 18=liveEnd n B
  coefficients : ∀i,i < samples n →
    readComplex final.memory B i=(resultPolynomial n k lambda K L R initial.memory).coeff i
  degree : (resultPolynomial n k lambda K L R initial.memory).degree < (samples n : WithBot ℕ)
  memory : ∀x,x < B ∨ scratchEnd radix n k B≤ x → final.memory x=initial.memory x
  indices : ∀i,49200≤ i → final.indices i=initial.indices i
  reals : ∀i,32≤ i → final.registers i=initial.registers i
  clock : ticks≤ NLAFFTClientReferenceCauchyPencilInterpolationProgram.clock radix n k

theorem interpolationProgram_correct (radix n k lambda K L R B : ℕ) (hRadix : 32≤ radix)
    (s : MachineState) (hp : s.pc=0)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hLambda : lambda+2*n≤ B) (hKs : K+2*k*k≤ B)
    (hLs : L+2*k*n≤ B) (hRs : R+2*n*k≤ B)
    (hNorm : ∀i,i < n → ‖readComplex s.memory lambda i‖≤2) :
    ∃ticks final,Output radix n k lambda K L R B ticks s final := by
  obtain ⟨tp,args,hpre⟩:=NLAFFTClientReferenceCauchyPencilInterpolationCoefficients.coefficients_prefix
    radix n k lambda K L R B hRadix s hp hn hk hlambda hK hL hR hB
    hLambda hKs hLs hRs hNorm
  let start : MachineState:={args with pc:=0}
  obtain ⟨tc,copied,he,hh,hpc,hCopy,hBound⟩:=NLAPolynomialPadCopy.padCopyProgram_correct
    (samples n) (samples n) (args.indices 16) B (resultPolynomial n k lambda K L R s.memory)
    (by rfl) (Or.inr (Or.inl (by simpa only [liveEnd] using hpre.separate)))
    start rfl hpre.capacity hpre.count rfl hpre.destination hpre.coefficients
  let done:=callResult radix 7 8 copied
  have hCall : execute (interpolationProgram radix) (tc+1) args=some done := by
    fft_as_aux_lemma =>
      exact (execute_call radix 7 8 NLAPolynomialPadCopy.padCopyProgram (by decide) rfl
          args copied hpre.pc tc he hh)
  have hcCopied : Cached n k B copied := by
    fft_as_aux_lemma =>
      exact (cached_high_transfer n k B 34 args copied hpre.ready.toCached (by decide) hCopy.indices)
  have hcDone:=cached_callResult radix 7 8 n k B copied hcCopied
  let final:=prepared radix 8 9 returnAssignments done
  have hReturn : execute (interpolationProgram radix) 7 done=some final := by
    fft_as_aux_lemma =>
      exact (setup_execution radix 8 9 returnAssignments (by decide) rfl done (callResult_pc radix 7 8 copied))
  obtain ⟨h0,h1,h15,h16,h17,h18⟩:=return_values radix n k B done hcDone
  have hMemFinal : final.memory=copied.memory := by
    fft_as_aux_lemma =>
      exact ((prepared_memory radix 8 9 returnAssignments done).trans (callResult_memory radix 7 8 copied))
  have hLive:=liveEnd_ge n B
  have hBound1:=interpolationBase_ge_live radix n k B
  have hBound2:=scratchEnd_ge_interpolation radix n k B
  refine ⟨tp+((tc+1)+7),final,?_,returned_halted radix done,
    h0,h1,h15,h16,h17,h18,?_,hpre.degree,?_,?_,?_,?_⟩
  · fft_as_aux_lemma =>
      rw [execute_add,hpre.execution,Option.bind_some,execute_add,hCall,Option.bind_some]
      exact hReturn
  · fft_as_aux_lemma =>
      intro i hi
      rw [hMemFinal]
      have h:=hCopy.coefficients i hi
      rw [NLANewtonReciprocal.truncate_eq_self _ _ hpre.degree] at h
      exact h
  · fft_as_aux_lemma =>
      intro x hx
      rw [hMemFinal]
      have hOut : x < B ∨ liveEnd n B≤ x := by
        rcases hx with h|h
        · exact Or.inl h
        · exact Or.inr (by omega)
      have hOld : x < liveEnd n B ∨ scratchEnd radix n k B≤ x := by omega
      exact (hCopy.memory x hOut).trans (hpre.memory x hOld)
  · fft_as_aux_lemma =>
      intro i hi
      exact (setting_high radix 8 9 returnAssignments done
        (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) i hi).trans
        ((congrFun (callResult_indices radix 7 8 copied) i).trans
          ((hCopy.indices i (by omega)).trans (hpre.indices i hi)))
  · fft_as_aux_lemma =>
      intro i hi
      exact (congrFun (prepared_reals radix 8 9 returnAssignments done) i).trans
        ((congrFun (callResult_reals radix 7 8 copied) i).trans
          ((hCopy.registers i (by omega)).trans (hpre.reals i hi)))
  · fft_as_aux_lemma =>
      have h:=hpre.clock
      unfold NLAFFTClientReferenceCauchyPencilInterpolationProgram.clock
      omega
  
end NLAFFTClientReferenceCauchyPencilInterpolationRoot
