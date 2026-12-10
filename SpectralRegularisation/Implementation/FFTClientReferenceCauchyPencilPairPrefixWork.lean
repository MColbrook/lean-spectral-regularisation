module

/- Attributed higher-client port of ReferenceCauchyPencilPairPrefixWork; original guarded
source SHA256 cde27b389a74b1cf9797317a4899e796f4e92a0f26d5ad90dde57930255625fa. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilPairAugmentationWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilPairLayoutWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilPairPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAFFTClientReferenceCauchyPencilPairProgram NLAFFTClientReferenceCauchyPencilPairCalls
open NLAFFTClientReferenceCauchyPencilPairData NLAFFTClientReferenceCauchyPencilPairFrames
open NLAFFTClientReferenceCauchyPencilPairLayout NLAFFTClientReferenceCauchyPencilPairCharpolyCopy
open NLAFFTClientReferenceCauchyPencilCharpolyValues NLAFFTClientReferenceCauchyPencilAugmentationAlgebra

structure Output (radix n k lambda K L R x y A ticks : ℕ) (initial final : MachineState) : Prop where
 execution : execute (pencilProgram radix) ticks initial=some final
 pc : final.pc=address radix 10
 cached : Cached n k lambda K L R x y A final
 p : ∀i,i < n+1 → readComplex final.memory (coefficientBase n k A) i=
   (representedMatrix n k lambda K L R initial.memory).charpoly.coeff i
 p1 : ∀i,i < n+1 → readComplex final.memory (p1Base n (coefficientBase n k A)) i=
   (augmentedMatrix n k lambda K L R x y initial.memory).charpoly.coeff i
 frame : Frame A (scratchEnd radix n k (coefficientBase n k A)) initial final
 clock : ticks ≤ NLAReferenceCauchyPencilAugmentationProgram.clock n k+
   NLAFFTClientReferenceCauchyPencilInterpolationProgram.clock radix n k+
   NLAFFTClientReferenceCauchyPencilInterpolationProgram.clock radix n (k+1)+24*(n+1)+160

theorem paired_prefix (radix n k lambda K L R x y A : ℕ) (hRadix : 32 ≤ radix) (s : MachineState)
    (hp : s.pc=0) (hn : s.indices 50100=n) (hk : s.indices 50101=k) (hlambda : s.indices 50102=lambda)
    (hK : s.indices 50103=K) (hL : s.indices 50104=L) (hR : s.indices 50105=R)
    (hx : s.indices 50106=x) (hy : s.indices 50107=y) (hA : s.indices 50108=A)
    (hLambda : lambda+2*n ≤ A) (hKs : K+2*k*k ≤ A) (hLs : L+2*k*n ≤ A)
    (hRs : R+2*n*k ≤ A) (hxs : x+2*n ≤ A) (hys : y+2*n ≤ A)
    (hNorm : ∀i,i < n → ‖readComplex s.memory lambda i‖ ≤ 2) :
    ∃ticks final,Output radix n k lambda K L R x y A ticks s final := by
  let B:=coefficientBase n k A
  let S:=scratch n B
  have hAB : A ≤ B:= by
    fft_as_aux_lemma =>
      exact (base_ge n k A)
  have hBS : B ≤ S:= by
    fft_as_aux_lemma =>
      exact (scratch_ge_base n B)
  have hSE : S ≤ scratchEnd radix n k B:= by
    fft_as_aux_lemma =>
      exact (end_ge_scratch radix n k B)
  obtain ⟨ta,arrays,hArrays⟩:=NLAFFTClientReferenceCauchyPencilPairAugmentation.augmentation_prefix
    radix n k lambda K L R x y A s hp hn hk hlambda hK hL hR hx hy hA hLambda hKs hLs hRs hxs hys hNorm
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩:=hArrays.arguments
  obtain ⟨t1,first,hFirst⟩:=charpoly_copy radix 3 n k lambda K L R S B 50210 copyPAssignments
    hRadix (by decide) (by decide) rfl rfl rfl rfl arrays hArrays.pc a0 a1 a2 a3 a4 a5 a6
    hArrays.cached.zero_eq hArrays.cached.words_eq hArrays.cached.scratch_eq hArrays.cached.B_eq
    (by unfold S scratch;omega) (hLambda.trans (hAB.trans hBS)) (hKs.trans (hAB.trans hBS))
    (hLs.trans (hAB.trans hBS)) (hRs.trans (hAB.trans hBS)) hArrays.norm
  have hcFirst : Cached n k lambda K L R x y A first := by
    fft_as_aux_lemma =>
      exact (cached_transfer n k lambda K L R x y A 50200 arrays first hArrays.cached (by decide) hFirst.high)
  let secondArgs:=prepared radix 6 7 secondAssignments first
  have hSecondArgs : execute (pencilProgram radix) 8 first=some secondArgs := by
    fft_as_aux_lemma =>
      simpa [secondArgs,secondAssignments] using setup_execution radix 6 7 secondAssignments
        (by decide) rfl first hFirst.pc
  have hcSecondArgs:=cached_prepared radix 6 7 n k lambda K L R x y A first hcFirst
    secondAssignments (Or.inr (Or.inl rfl))
  have fPrepare : Frame B (NLAFFTClientReferenceCauchyPencilInterpolationData.scratchEnd radix n k S) first secondArgs := by
    fft_as_aux_lemma =>
      exact (prepared_frame radix 6 7 _ _ secondAssignments first (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have fBeforeSecond:=hFirst.frame.trans fPrepare
  have hNormSecond : ∀i,i < n → ‖readComplex secondArgs.memory lambda i‖ ≤ 2 := by
    fft_as_aux_lemma =>
      intro i hi
      rw [fBeforeSecond.read_before lambda n i (hLambda.trans hAB) hi]
      exact hArrays.norm i hi
  rcases augmented_sources n k A with ⟨hAugK,hAugL,hAugR⟩
  have hAugmented : representedMatrix n (k+1) lambda
      (NLAReferenceCauchyPencilAugmentationData.kBase k A)
      (NLAReferenceCauchyPencilAugmentationData.lBase k A)
      (NLAReferenceCauchyPencilAugmentationData.rBase n k A) secondArgs.memory=
        augmentedMatrix n k lambda K L R x y s.memory := by
    fft_as_aux_lemma =>
      exact ((fBeforeSecond.representedMatrix n (k+1) lambda _ _ _ (hLambda.trans hAB) hAugK hAugL hAugR).trans hArrays.augmented)
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩:=second_arguments radix n k lambda K L R x y A first hcFirst
  obtain ⟨t2,second,hSecond⟩:=charpoly_copy radix 7 n (k+1) lambda
    (NLAReferenceCauchyPencilAugmentationData.kBase k A)
    (NLAReferenceCauchyPencilAugmentationData.lBase k A)
    (NLAReferenceCauchyPencilAugmentationData.rBase n k A) S (p1Base n B) 50213 copyP1Assignments
      hRadix (by decide) (by decide) rfl rfl rfl rfl secondArgs (prepared_pc radix 6 7 secondAssignments first)
      b0 b1 b2 b3 b4 b5 b6 hcSecondArgs.zero_eq hcSecondArgs.words_eq hcSecondArgs.scratch_eq hcSecondArgs.p1_eq
      (by unfold S scratch p1Base;omega) (hLambda.trans (hAB.trans hBS))
      (hAugK.trans hBS) (hAugL.trans hBS) (hAugR.trans hBS) hNormSecond
  have hcSecond : Cached n k lambda K L R x y A second := by
    fft_as_aux_lemma =>
      exact (cached_transfer n k lambda K L R x y A 50200 secondArgs second hcSecondArgs (by decide) hSecond.high)
  have fAll : Frame A (scratchEnd radix n k B) s second := by
    fft_as_aux_lemma =>
      exact ((hArrays.frame.widen (by omega) (hBS.trans hSE)).trans
          ((hFirst.frame.widen hAB (first_end_le radix n k B)).trans
            ((prepared_frame radix 6 7 A (scratchEnd radix n k B) secondAssignments first
              (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans
                (hSecond.frame.widen (hAB.trans (live_layout n B).1) (second_end_le radix n k B)))))
  have hAfterArrays : execute (pencilProgram radix) (t1+(8+t2)) arrays=some second := by
    fft_as_aux_lemma =>
      rw [execute_add,hFirst.execution,Option.bind_some,execute_add,hSecondArgs,Option.bind_some,hSecond.execution]
  have hmSecondArgs : secondArgs.memory=first.memory:= by
    fft_as_aux_lemma =>
      exact (prepared_memory radix 6 7 secondAssignments first)
  refine ⟨ta+(t1+(8+t2)),second,?_,hSecond.pc,hcSecond,?_,?_,fAll,?_⟩
  · fft_as_aux_lemma =>
      rw [execute_add,hArrays.execution,Option.bind_some,hAfterArrays]
  · fft_as_aux_lemma =>
      intro i hi
      rw [hSecond.frame.read_before B (n+1) i (by rfl) hi,hmSecondArgs]
      exact (hFirst.coefficients i hi).trans (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ=>M.charpoly.coeff i) hArrays.original)
  · fft_as_aux_lemma =>
      intro i hi
      exact (hSecond.coefficients i hi).trans (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ=>M.charpoly.coeff i) hAugmented)
  · fft_as_aux_lemma =>
      have ha:=hArrays.clock
      have h1:=hFirst.clock
      have h2:=hSecond.clock
      omega
  
end NLAFFTClientReferenceCauchyPencilPairPrefix
