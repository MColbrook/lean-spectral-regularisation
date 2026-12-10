module

/- Attributed higher-client port of ReferenceCauchyPencilPairAugmentationWork; original
guarded source SHA256 33c02930be32cc4e91f4062f5c8f4f57117ea28716c60ee47a74fd16d6e75914.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilPairFramesWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilAugmentationAlgebraWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilPairAugmentation
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAFFTClientReferenceCauchyPencilPairProgram NLAFFTClientReferenceCauchyPencilPairCalls
open NLAFFTClientReferenceCauchyPencilPairData NLAFFTClientReferenceCauchyPencilPairFrames
open NLAFFTClientReferenceCauchyPencilCharpolyValues NLAFFTClientReferenceCauchyPencilAugmentationAlgebra

structure Output (radix n k lambda K L R x y A ticks : ℕ) (initial final : MachineState) : Prop where
 execution : execute (pencilProgram radix) ticks initial=some final
 pc : final.pc=address radix 3
 cached : Cached n k lambda K L R x y A final
 arguments : final.indices 47600=n ∧ final.indices 47601=k ∧ final.indices 47602=lambda ∧
   final.indices 47603=K ∧ final.indices 47604=L ∧ final.indices 47605=R ∧
   final.indices 47606=scratch n (coefficientBase n k A)
 original : representedMatrix n k lambda K L R final.memory=representedMatrix n k lambda K L R initial.memory
 augmented : representedMatrix n (k+1) lambda
   (NLAReferenceCauchyPencilAugmentationData.kBase k A)
   (NLAReferenceCauchyPencilAugmentationData.lBase k A)
   (NLAReferenceCauchyPencilAugmentationData.rBase n k A) final.memory=
     augmentedMatrix n k lambda K L R x y initial.memory
 norm : ∀i,i < n → ‖readComplex final.memory lambda i‖ ≤ 2
 frame : Frame A (coefficientBase n k A) initial final
 clock : ticks ≤ NLAReferenceCauchyPencilAugmentationProgram.clock n k+80

theorem augmentation_prefix (radix n k lambda K L R x y A : ℕ) (s : MachineState)
    (hp : s.pc=0) (hn : s.indices 50100=n) (hk : s.indices 50101=k) (hlambda : s.indices 50102=lambda)
    (hK : s.indices 50103=K) (hL : s.indices 50104=L) (hR : s.indices 50105=R)
    (hx : s.indices 50106=x) (hy : s.indices 50107=y) (hA : s.indices 50108=A)
    (hLambda : lambda+2*n ≤ A) (hKs : K+2*k*k ≤ A) (hLs : L+2*k*n ≤ A)
    (hRs : R+2*n*k ≤ A) (hxs : x+2*n ≤ A) (hys : y+2*n ≤ A)
    (hNorm : ∀i,i < n → ‖readComplex s.memory lambda i‖ ≤ 2) :
    ∃ticks final,Output radix n k lambda K L R x y A ticks s final := by
  let args:=prepared radix 0 1 setupAssignments s
  have hSetup : execute (pencilProgram radix) (setupAssignments.length+1) s=some args := by
    fft_as_aux_lemma =>
      exact (setup_execution radix 0 1 setupAssignments (by decide) rfl s (by simpa [address] using hp))
  have hcArgs:=setup_cached radix n k lambda K L R x y A s hn hk hlambda hK hL hR hx hy hA
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩:=setup_arguments radix n k lambda K L R x y A s
    hn hk hlambda hK hL hR hx hy hA
  let start : MachineState:={args with pc:=0}
  obtain ⟨ta,arrays,hArrays⟩:=NLAReferenceCauchyPencilAugmentationRoot.augmentationProgram_correct
    0 n k K L R x y A start rfl a0 a1 a2 a3 a4 a5 a6 a7 hKs hLs hRs hxs hys
  let augmented:=callResult radix 1 2 arrays
  have hAugment : execute (pencilProgram radix) (ta+1) args=some augmented := by
    fft_as_aux_lemma =>
      exact (execute_call radix 1 2 (NLAReferenceCauchyPencilAugmentationProgram.augmentationProgram 0)
          (by decide) rfl args arrays (prepared_pc radix 0 1 setupAssignments s) ta
          hArrays.execution hArrays.halted)
  have hcArrays : InputCache n k lambda K L R x y A arrays := by
    fft_as_aux_lemma =>
      exact (input_transfer n k lambda K L R x y A 49950 args arrays hcArgs (by decide) hArrays.frame.indices)
  have hcAugmented : InputCache n k lambda K L R x y A augmented := by
    fft_as_aux_lemma =>
      exact (input_transfer n k lambda K L R x y A 50200 arrays augmented hcArrays (by decide) (fun _ _=>rfl))
  have ha15 : augmented.indices 15=NLAReferenceCauchyPencilAugmentationData.kBase k A := by
    fft_as_aux_lemma =>
      exact (hArrays.kPointer)
  have ha16 : augmented.indices 16=NLAReferenceCauchyPencilAugmentationData.lBase k A := by
    fft_as_aux_lemma =>
      exact (hArrays.lPointer)
  have ha17 : augmented.indices 17=NLAReferenceCauchyPencilAugmentationData.rBase n k A := by
    fft_as_aux_lemma =>
      exact (hArrays.rPointer)
  have ha18 : augmented.indices 18=coefficientBase n k A := by
    fft_as_aux_lemma =>
      exact (hArrays.frontier)
  let final:=prepared radix 2 3 firstAssignments augmented
  have hPrepare : execute (pencilProgram radix) (firstAssignments.length+1) augmented=some final := by
    fft_as_aux_lemma =>
      exact (setup_execution radix 2 3 firstAssignments (by decide) rfl augmented (callResult_pc radix 1 2 arrays))
  have hcFinal:=first_cached radix n k lambda K L R x y A augmented hcAugmented ha15 ha16 ha17 ha18
  have hArgs:=first_arguments radix n k lambda K L R x y A augmented hcAugmented ha18
  have fKernel : Frame A (coefficientBase n k A) args augmented := by
    fft_as_aux_lemma =>
      exact (⟨hArrays.frame.memory,fun i hi=>hArrays.frame.indices i (by omega),hArrays.frame.reals⟩)
  have fInitial : Frame A (coefficientBase n k A) s augmented := by
    fft_as_aux_lemma =>
      exact ((prepared_frame radix 0 1 _ _ setupAssignments s (Or.inl rfl)).trans fKernel)
  have fAll : Frame A (coefficientBase n k A) s final := by
    fft_as_aux_lemma =>
      exact (fInitial.trans (prepared_frame radix 2 3 _ _ firstAssignments augmented (Or.inr (Or.inl rfl))))
  have hmFinal : final.memory=arrays.memory := by
    fft_as_aux_lemma =>
      exact ((prepared_memory radix 2 3 firstAssignments augmented).trans (callResult_memory radix 1 2 arrays))
  have hmStart : start.memory=s.memory := by
    fft_as_aux_lemma =>
      exact (prepared_memory radix 0 1 setupAssignments s)
  refine ⟨(setupAssignments.length+1)+((ta+1)+(firstAssignments.length+1)),final,?_,
    prepared_pc radix 2 3 firstAssignments augmented,hcFinal,hArgs,
    fAll.representedMatrix n k lambda K L R hLambda hKs hLs hRs,?_,?_,fAll,?_⟩
  · fft_as_aux_lemma =>
      rw [execute_add,hSetup,Option.bind_some,execute_add,hAugment,Option.bind_some,hPrepare]
  · fft_as_aux_lemma =>
      rw [hmFinal,represented_augmented 0 n k lambda K L R x y A ta start arrays hArrays hLambda,hmStart]
  · fft_as_aux_lemma =>
      intro i hi
      rw [fAll.read_before lambda n i hLambda hi]
      exact hNorm i hi
  · fft_as_aux_lemma =>
      have hAC:=hArrays.clock
      simp only [setupAssignments,firstAssignments,List.length_cons,List.length_nil]
      omega
  
end NLAFFTClientReferenceCauchyPencilPairAugmentation
