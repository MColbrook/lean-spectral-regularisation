module

/- Attributed higher-client port of ReferenceCauchyPencilPairRootWork; original guarded
source SHA256 50f41a9e2debdd7b77aee0a1f9137c2e704ebce5d368853541c08728586ac3d6. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilPairPrefixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilPairRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAFFTClientReferenceCauchyPencilPairProgram NLAFFTClientReferenceCauchyPencilPairCalls
open NLAFFTClientReferenceCauchyPencilPairData NLAFFTClientReferenceCauchyPencilPairFrames NLAFFTClientReferenceCauchyPencilPairLayout
open NLAFFTClientReferenceCauchyPencilCharpolyValues NLAFFTClientReferenceCauchyPencilAugmentationAlgebra

structure Data (radix n k lambda K L R x y A ticks : ℕ) (initial final : MachineState) : Prop where
 count : final.indices 0=n+1
 size : final.indices 1=k
 pPointer : final.indices 15=coefficientBase n k A
 p1Pointer : final.indices 16=p1Base n (coefficientBase n k A)
 qPointer : final.indices 17=qBase n (coefficientBase n k A)
 scratchStart : final.indices 18=scratch n (coefficientBase n k A)
 p : ∀i,i < n+1 → readComplex final.memory (coefficientBase n k A) i=
   (representedMatrix n k lambda K L R initial.memory).charpoly.coeff i
 p1 : ∀i,i < n+1 → readComplex final.memory (p1Base n (coefficientBase n k A)) i=
   (augmentedMatrix n k lambda K L R x y initial.memory).charpoly.coeff i
 q : ∀i,i < n+1 → readComplex final.memory (qBase n (coefficientBase n k A)) i=
   ((representedMatrix n k lambda K L R initial.memory).charpoly-
     (augmentedMatrix n k lambda K L R x y initial.memory).charpoly).coeff i
 pencil : ∀t : ℂ,(representedMatrix n k lambda K L R initial.memory+
     t • outerProduct (lambdaVector n x initial.memory) (fun j=>star (lambdaVector n y initial.memory j))).charpoly=
       (representedMatrix n k lambda K L R initial.memory).charpoly-
         Polynomial.C t*((representedMatrix n k lambda K L R initial.memory).charpoly-
           (augmentedMatrix n k lambda K L R x y initial.memory).charpoly)
 frame : Frame A (scratchEnd radix n k (coefficientBase n k A)) initial final
 clock : ticks ≤ NLAFFTClientReferenceCauchyPencilPairProgram.clock radix n k

structure Output (radix n k lambda K L R x y A ticks : ℕ) (initial final : MachineState) : Prop
    extends Data radix n k lambda K L R x y A ticks initial final where
 execution : execute (pencilProgram radix) ticks initial=some final
 halted : Halted (pencilProgram radix) final

theorem pencilProgram_correct (radix n k lambda K L R x y A : ℕ) (hRadix : 32 ≤ radix) (s : MachineState)
    (hp : s.pc=0) (hn : s.indices 50100=n) (hk : s.indices 50101=k) (hlambda : s.indices 50102=lambda)
    (hK : s.indices 50103=K) (hL : s.indices 50104=L) (hR : s.indices 50105=R)
    (hx : s.indices 50106=x) (hy : s.indices 50107=y) (hA : s.indices 50108=A)
    (hLambda : lambda+2*n ≤ A) (hKs : K+2*k*k ≤ A) (hLs : L+2*k*n ≤ A)
    (hRs : R+2*n*k ≤ A) (hxs : x+2*n ≤ A) (hys : y+2*n ≤ A)
    (hNorm : ∀i,i < n → ‖readComplex s.memory lambda i‖ ≤ 2) :
    ∃ticks final,Output radix n k lambda K L R x y A ticks s final := by
  let B:=coefficientBase n k A
  let S:=scratch n B
  obtain ⟨tp,paired,hPaired⟩:=NLAFFTClientReferenceCauchyPencilPairPrefix.paired_prefix
    radix n k lambda K L R x y A hRadix s hp hn hk hlambda hK hL hR hx hy hA
      hLambda hKs hLs hRs hxs hys hNorm
  let args:=prepared radix 10 11 differenceAssignments paired
  have hArgs : execute (pencilProgram radix) 5 paired=some args := by
    fft_as_aux_lemma =>
      simpa [args,differenceAssignments] using setup_execution radix 10 11 differenceAssignments
        (by decide) rfl paired hPaired.pc
  have hcArgs:=cached_prepared radix 10 11 n k lambda K L R x y A paired hPaired.cached
    differenceAssignments (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨a0,a15,a16,a17⟩:=difference_arguments radix n k lambda K L R x y A paired hPaired.cached
  let start : MachineState:={args with pc:=0}
  obtain ⟨td,difference,heD,hhD,hQ,hDM,hDI,hDR,hDC⟩:=
    NLAOrdinaryPolynomialDifferenceRow.differenceProgram_correct (n+1) B (p1Base n B) (qBase n B)
      start rfl a0 a15 a16 a17 (Or.inr (by unfold qBase;omega))
      (Or.inr (by unfold p1Base qBase;omega))
  let done:=callResult radix 11 12 difference
  have hDifference : execute (pencilProgram radix) (td+1) args=some done := by
    fft_as_aux_lemma =>
      exact (execute_call radix 11 12 NLARealWordSubtract.subtractProgram (by decide) rfl args difference
          (prepared_pc radix 10 11 differenceAssignments paired) td heD hhD)
  have hcDifference : Cached n k lambda K L R x y A difference := by
    fft_as_aux_lemma =>
      exact (cached_transfer n k lambda K L R x y A 7 args difference hcArgs (by decide) hDI)
  have hcDone:=cached_callResult radix 11 12 n k lambda K L R x y A difference hcDifference
  let final:=prepared radix 12 13 returnAssignments done
  have hReturn : execute (pencilProgram radix) 7 done=some final := by
    fft_as_aux_lemma =>
      simpa [final,returnAssignments] using setup_execution radix 12 13 returnAssignments (by decide) rfl
        done (callResult_pc radix 11 12 difference)
  have hQEnd : qBase n B+2*(n+1)=S := by
    fft_as_aux_lemma =>
      exact (by unfold S qBase scratch;omega)
  rw [hQEnd] at hDM
  have fKernel : Frame (qBase n B) S args done := by
    fft_as_aux_lemma =>
      exact (⟨hDM,fun i hi=>hDI i (by omega),fun i hi=>hDR i (by omega)⟩)
  have fQ : Frame (qBase n B) S paired final := by
    fft_as_aux_lemma =>
      exact ((prepared_frame radix 10 11 _ _ differenceAssignments paired
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans
          (fKernel.trans (prepared_frame radix 12 13 _ _ returnAssignments done
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
  have hAB : A ≤ B:= by
    fft_as_aux_lemma =>
      exact (base_ge n k A)
  have hBq : B ≤ qBase n B := by
    fft_as_aux_lemma =>
      exact (by unfold qBase;omega)
  have fAll : Frame A (scratchEnd radix n k B) s final := by
    fft_as_aux_lemma =>
      exact (hPaired.frame.trans (fQ.widen (hAB.trans hBq) (end_ge_scratch radix n k B)))
  have hmReturn : final.memory=done.memory:= by
    fft_as_aux_lemma =>
      exact (prepared_memory radix 12 13 returnAssignments done)
  have hmDone : done.memory=difference.memory:= by
    fft_as_aux_lemma =>
      exact (callResult_memory radix 11 12 difference)
  have hmStart : start.memory=paired.memory:= by
    fft_as_aux_lemma =>
      exact (prepared_memory radix 10 11 differenceAssignments paired)
  obtain ⟨r0,r1,r15,r16,r17,r18⟩:=return_arguments radix n k lambda K L R x y A done hcDone
  have hData : Data radix n k lambda K L R x y A (tp+(5+((td+1)+7))) s final := by
    fft_as_aux_lemma =>
      refine ⟨r0,r1,r15,r16,r17,r18,?_,?_,?_,pencil_identity n k lambda K L R x y s.memory,fAll,?_⟩
      · intro i hi
        rw [fQ.read_before B (n+1) i (by unfold qBase;omega) hi]
        exact hPaired.p i hi
      · intro i hi
        rw [fQ.read_before (p1Base n B) (n+1) i (by unfold p1Base qBase;omega) hi]
        exact hPaired.p1 i hi
      · intro i hi
        rw [hmReturn,hmDone]
        have h:=hQ i hi
        rw [hmStart,hPaired.p i hi,hPaired.p1 i hi] at h
        exact h.trans (Polynomial.coeff_sub _ _ i).symm
      · have hPC:=hPaired.clock
        unfold NLAFFTClientReferenceCauchyPencilPairProgram.clock
        omega
  refine ⟨tp+(5+((td+1)+7)),final,hData,?_,program_halted radix final (prepared_pc radix 12 13 returnAssignments done)⟩
  rw [execute_add,hPaired.execution,Option.bind_some,execute_add,hArgs,Option.bind_some,
    execute_add,hDifference,Option.bind_some,hReturn]

end NLAFFTClientReferenceCauchyPencilPairRoot
