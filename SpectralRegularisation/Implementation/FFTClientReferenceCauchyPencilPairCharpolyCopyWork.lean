module

/- Attributed higher-client port of ReferenceCauchyPencilPairCharpolyCopyWork; original
guarded source SHA256 1691898a5c270a2b231addc66cf46a76005fa03f6c3cfe0ab2cd6377eee90ca8.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilPairFramesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilPairCharpolyCopy
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAFFTClientReferenceCauchyPencilPairProgram NLAFFTClientReferenceCauchyPencilPairCalls
open NLAFFTClientReferenceCauchyPencilPairFrames NLAFFTClientReferenceCauchyPencilCharpolyValues

theorem scratch_ge (radix n k S : ℕ) : S ≤ NLAFFTClientReferenceCauchyPencilInterpolationData.scratchEnd radix n k S :=
  (NLAFFTClientReferenceCauchyPencilInterpolationData.liveEnd_ge n S).trans
    ((NLAFFTClientReferenceCauchyPencilInterpolationData.interpolationBase_ge_live radix n k S).trans
      (NLAFFTClientReferenceCauchyPencilInterpolationData.scratchEnd_ge_interpolation radix n k S))

structure Output (radix b n width lambda K L R S O ticks : ℕ) (initial final : MachineState) : Prop where
 execution : execute (pencilProgram radix) ticks initial=some final
 pc : final.pc=address radix (b+3)
 coefficients : ∀i,i < n+1 → readComplex final.memory O i=
   (representedMatrix n width lambda K L R initial.memory).charpoly.coeff i
 frame : Frame O (NLAFFTClientReferenceCauchyPencilInterpolationData.scratchEnd radix n width S) initial final
 high : ∀i,50200 ≤ i → final.indices i=initial.indices i
 clock : ticks ≤ NLAFFTClientReferenceCauchyPencilInterpolationProgram.clock radix n width+12*(n+1)+20

theorem charpoly_copy (radix b n width lambda K L R S O d : ℕ) (xs : List Assignment)
    (hRadix : 32 ≤ radix) (hb : b+2 < 14) (hd : 49200 ≤ d)
    (hXs : xs=[.add 0 50212 50290,.add 15 50215 50290,.add 16 d 50290])
    (hBlock : block radix b=call radix b (b+1) (NLAFFTClientReferenceCauchyPencilInterpolationProgram.interpolationProgram radix))
    (hArgsBlock : block radix (b+1)=call radix (b+1) (b+2) (program xs))
    (hCopyBlock : block radix (b+2)=call radix (b+2) (b+3) copyWordsProgram)
    (s : MachineState) (hp : s.pc=address radix b)
    (hn : s.indices 47600=n) (hw : s.indices 47601=width) (hlambda : s.indices 47602=lambda)
    (hK : s.indices 47603=K) (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hS : s.indices 47606=S)
    (hZero : s.indices 50290=0) (hWords : s.indices 50212=2*(n+1))
    (hScratch : s.indices 50215=S) (hDestination : s.indices d=O)
    (hSeparate : O+2*(n+1) ≤ S)
    (hLambda : lambda+2*n ≤ S) (hKs : K+2*width*width ≤ S)
    (hLs : L+2*width*n ≤ S) (hRs : R+2*n*width ≤ S)
    (hNorm : ∀i,i < n → ‖readComplex s.memory lambda i‖ ≤ 2) :
    ∃ticks final,Output radix b n width lambda K L R S O ticks s final := by
  let start : MachineState:={s with pc:=0}
  obtain ⟨tp,polynomial,hPoly,hCoeffs⟩:=NLAFFTClientReferenceCauchyPencilCharpolyExecution.charpolyProgram_correct
    radix n width lambda K L R S hRadix start rfl hn hw hlambda hK hL hR hS hLambda hKs hLs hRs hNorm
  let ready:=callResult radix b (b+1) polynomial
  have hP : execute (pencilProgram radix) (tp+1) s=some ready := by
    fft_as_aux_lemma =>
      exact (execute_call radix b (b+1) (NLAFFTClientReferenceCauchyPencilInterpolationProgram.interpolationProgram radix)
          (by omega) hBlock s polynomial hp tp hPoly.execution hPoly.halted)
  have hIndex (i : ℕ) (hi : 49200 ≤ i) : ready.indices i=s.indices i := by
    fft_as_aux_lemma =>
      exact (hPoly.indices i hi)
  let args:=prepared radix (b+1) (b+2) xs ready
  have hA : execute (pencilProgram radix) (xs.length+1) ready=some args := by
    fft_as_aux_lemma =>
      exact (setup_execution radix (b+1) (b+2) xs (by omega) hArgsBlock ready (callResult_pc radix b (b+1) polynomial))
  have a0 : args.indices 0=2*(n+1) := by
    fft_as_aux_lemma =>
      simp [args,prepared_index,hXs,run,applyAssignment,value,destination,
        hIndex 50212 (by decide),hIndex 50290 (by decide),hWords,hZero]
  have a15 : args.indices 15=S := by
    fft_as_aux_lemma =>
      simp [args,prepared_index,hXs,run,applyAssignment,value,destination,
        hIndex 50215 (by decide),hIndex 50290 (by decide),hScratch,hZero]
  have a16 : args.indices 16=O := by
    fft_as_aux_lemma =>
      have hd0 : d≠0 := by omega
      have hd15 : d≠15 := by omega
      simp [args,prepared_index,hXs,run,applyAssignment,value,destination,
        hIndex d hd,hIndex 50290 (by decide),hDestination,hZero,hd0,hd15]
  have hArgsHigh (i : ℕ) (hi : 50200 ≤ i) : args.indices i=ready.indices i := by
    fft_as_aux_lemma =>
      apply prepared_high
      simp only [hXs,List.mem_cons,List.not_mem_nil,or_false]
      intro a ha
      rcases ha with rfl|rfl|rfl <;> simp only [destination] <;> omega
  let copyStart : MachineState:={args with pc:=0}
  obtain ⟨tc,copied,heC,hhC,hCW,hCM,_c0,hCI,hCC⟩:=copyWordsProgram_correct (2*(n+1)) S O
    copyStart rfl a0 a15 a16 (Or.inl hSeparate)
  have hCR:=NLAOrdinaryRowAppendData.copy_real_frame tc copyStart copied heC
  let final:=callResult radix (b+2) (b+3) copied
  have hC : execute (pencilProgram radix) (tc+1) args=some final := by
    fft_as_aux_lemma =>
      exact (execute_call radix (b+2) (b+3) copyWordsProgram hb hCopyBlock args copied
          (prepared_pc radix (b+1) (b+2) xs ready) tc heC hhC)
  have hEnd:=scratch_ge radix n width S
  have fPoly : Frame O (NLAFFTClientReferenceCauchyPencilInterpolationData.scratchEnd radix n width S) s ready := by
    fft_as_aux_lemma =>
      refine ⟨?_,fun i hi=>hPoly.indices i (by omega),hPoly.reals⟩
      intro z hz
      apply hPoly.memory z
      omega
  have fArgs : Frame O (NLAFFTClientReferenceCauchyPencilInterpolationData.scratchEnd radix n width S) ready args := by
    fft_as_aux_lemma =>
      exact (⟨fun z _=>congrFun (prepared_memory radix (b+1) (b+2) xs ready) z,
          fun i hi=>hArgsHigh i (by omega),fun i _=>congrFun (prepared_reals radix (b+1) (b+2) xs ready) i⟩)
  have fCopy : Frame O (NLAFFTClientReferenceCauchyPencilInterpolationData.scratchEnd radix n width S) args final := by
    fft_as_aux_lemma =>
      refine ⟨?_,fun i hi=>hCI i (by omega),hCR⟩
      intro z hz
      apply hCM z
      omega
  have hmFinal : final.memory=copied.memory := by
    fft_as_aux_lemma =>
      exact (callResult_memory radix (b+2) (b+3) copied)
  have hmArgs : args.memory=ready.memory := by
    fft_as_aux_lemma =>
      exact (prepared_memory radix (b+1) (b+2) xs ready)
  have hmReady : ready.memory=polynomial.memory := by
    fft_as_aux_lemma =>
      exact (callResult_memory radix b (b+1) polynomial)
  have hmCopy : copyStart.memory=polynomial.memory := by
    fft_as_aux_lemma =>
      change args.memory=polynomial.memory
      exact hmArgs.trans hmReady
  refine ⟨(tp+1)+((xs.length+1)+(tc+1)),final,?_,callResult_pc radix (b+2) (b+3) copied,
    ?_,fPoly.trans (fArgs.trans fCopy),?_,?_⟩
  · fft_as_aux_lemma =>
      rw [execute_add,hP,Option.bind_some,execute_add,hA,Option.bind_some,hC]
  · fft_as_aux_lemma =>
      intro i hi
      rw [hmFinal]
      have hc:=NLAOrdinaryComplexConcatenateData.copied_complex_words copyStart.memory copied.memory S O (n+1) i hCW hi
      rw [hmCopy] at hc
      exact hc.trans (hCoeffs i hi)
  · fft_as_aux_lemma =>
      intro i hi
      exact (hCI i (by omega)).trans ((hArgsHigh i hi).trans (hIndex i (by omega)))
  · fft_as_aux_lemma =>
      have hPC:=hPoly.clock
      simp only [hXs,List.length_cons,List.length_nil]
      omega
  
end NLAFFTClientReferenceCauchyPencilPairCharpolyCopy
