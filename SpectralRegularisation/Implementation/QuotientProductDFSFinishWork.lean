module

public import SpectralRegularisation.Implementation.QuotientProductDFSThirdFFTWork
public import SpectralRegularisation.Implementation.QuotientProductDFSDecoderWork
public import SpectralRegularisation.Implementation.QuotientProductDFSInvariantWork
public import SpectralRegularisation.Implementation.RootFinalProductMeaningWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSFinish
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls
open NLAQuotientProductDFSCached NLAQuotientProductDFSData
open NLAQuotientProductDFSInvariant NLAQuotientProductBFSShape

theorem finish_node (hRoot arenaRoot aRoot bRoot h arena a b S : ℕ)
    (initial basis s : MachineState) (hp : s.pc=address 21)
    (hg : Globals hRoot arenaRoot aRoot bRoot s)
    (hs : NLAQuotientProductDFSPreparedSpectra.Result h arena a b S initial basis)
    (hi : RunInvariant h arena S initial basis (transformLength h) s) :
    ∃ticks final,execute dfsProgram ticks s=some final ∧ final.pc=address 25 ∧
      NodeResult h arena a b S initial final ∧ ticks ≤ 3000*2^h*(h+1) := by
 obtain ⟨tf,fftInput,fft,hef,hfp,hfn,hFFT,hfMem,hfHigh,hfReal,hfTime⟩ :=
  NLAQuotientProductDFSThirdFFT.third_fft hRoot arenaRoot aRoot bRoot h arena S
   s hp hg hi.node
 have hgf:=globals_transfer hRoot arenaRoot aRoot bRoot s fft hg
  (fun i hii _=>hfHigh i hii)
 obtain ⟨td,final,decoderInput,hed,hdp,hdn,hDecoder,hdMem,hdHigh,hdReal,hdTime⟩ :=
  NLAQuotientProductDFSDecoder.decoder_execution hRoot arenaRoot aRoot bRoot h arena S
   fftInput fft hfp hgf hfn hFFT
 have hfirst : ∀q,q<transformLength h →
     NLAQuotientFFTCoefficientCodec.encoded (coefficientDim h)
       (NLARootQuotientProductBridge.memoryBlocks (coefficientDim h) (arena+4*2^h)
         basis.memory q) =
     NLAQuotientFFTOrthogonality.transform (transformLength h)
       ((NLAQuotientFFTPrincipalRoot.quotientRoot ℂ (coefficientDim h))^(runtimeStep h))
       (NLARootPackedForwardMeaning.paddedClasses (blockCount h) (blockWidth h)
         a initial.memory) q := by
  intro q hq
  exact hs.left_values q hq
 have hsecond : ∀q,q<transformLength h →
     NLAQuotientFFTCoefficientCodec.encoded (coefficientDim h)
       (NLARootQuotientProductBridge.memoryBlocks (coefficientDim h) (arena+12*2^h)
         basis.memory q) =
     NLAQuotientFFTOrthogonality.transform (transformLength h)
       ((NLAQuotientFFTPrincipalRoot.quotientRoot ℂ (coefficientDim h))^(runtimeStep h))
       (NLARootPackedForwardMeaning.paddedClasses (blockCount h) (blockWidth h)
         b initial.memory) q := by
  intro q hq
  exact hs.right_values q hq
 have hproducts : ∀q,q<transformLength h →
     NLAQuotientFFTCoefficientCodec.encoded (coefficientDim h)
       (NLARootQuotientProductBridge.memoryBlocks (coefficientDim h) (arena+20*2^h)
         s.memory q) =
     NLAQuotientFFTCoefficientCodec.encoded (coefficientDim h)
       (NLARootQuotientProductBridge.memoryBlocks (coefficientDim h) (arena+4*2^h)
         basis.memory q) *
     NLAQuotientFFTCoefficientCodec.encoded (coefficientDim h)
       (NLARootQuotientProductBridge.memoryBlocks (coefficientDim h) (arena+12*2^h)
         basis.memory q) := by
  intro q hq
  exact hi.values q hq
 have hvalues := NLARootFinalProductMeaning.shaped_fft_product_coefficients h a b
   (arena+4*2^h) (arena+12*2^h) (arena+20*2^h) (arena+28*2^h) arena
   initial.memory basis.memory s fftInput fft decoderInput final hfirst hsecond hproducts
   hFFT hfMem hDecoder hdMem
 have hcap : transformLength h*blockWidth h=2*2^h := by
  unfold transformLength
  rw [Nat.mul_assoc,capacity_factorization]
 have he:=NLAScalarTrialSelector.execute_trans dfsProgram tf td s fft final hef hed
 refine ⟨tf+td,final,he,hdp,?_,?_⟩
 · refine ⟨hdn,?_,?_,?_,?_,?_⟩
   · intro i hii
     exact hvalues i hii
   · intro x hx
     have hdOut : x<arena ∨ arena+2*(transformLength h)*(blockWidth h) ≤ x := by
      have heq : 2*(transformLength h)*(blockWidth h)=2*(transformLength h*blockWidth h) := by ring
      rw [heq,hcap]
      omega
     have hfOut : x<arena+28*2^h ∨
         NLAQuotientFFTInvariant.arenaEnd (h/2+1) (coefficientDim h)
           (arena+28*2^h) ≤ x := by
      rw [NLAQuotientProductDFSSpectrumGeometry.arena_end]
      omega
     exact (hDecoder.memoryFrame x hdOut).trans ((congrFun hdMem x).trans
       ((hFFT.memoryFrame x hfOut).trans ((congrFun hfMem x).trans (hi.memoryFrame x hx))))
   · intro i hil hir
     exact (hdHigh i hil).trans ((hfHigh i hil).trans (hi.globalFrame i hil hir))
   · intro i hii
     exact (hdHigh i (by omega)).trans ((hfHigh i (by omega)).trans (hi.indexFrame i hii))
   · intro i hii
     exact (hdReal i (by omega)).trans ((hfReal i (by omega)).trans (hi.realFrame i hii))
 · have hm:=Nat.mul_le_mul_left (500*2^h) (by omega : 1 ≤ h+1)
   simp only [Nat.mul_one] at hm
   nlinarith only [hfTime,hdTime,hm]

end NLAQuotientProductDFSFinish
