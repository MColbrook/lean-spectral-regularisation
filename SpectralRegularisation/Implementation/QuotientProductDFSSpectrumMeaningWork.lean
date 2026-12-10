module

public import SpectralRegularisation.Implementation.QuotientProductDFSSpectrumWork
public import SpectralRegularisation.Implementation.QuotientProductDFSMemoryWork
public import SpectralRegularisation.Implementation.RootPackedForwardMeaningWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSSpectrumMeaning
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCached NLAQuotientProductBFSShape
open NLAQuotientProductDFSSpectrumGeometry NLAQuotientProductDFSSpectrum
open NLAQuotientProductDFSMemory NLAQuotientFFTCoefficientCodec NLAQuotientFFTPrincipalRoot

theorem spectrum_correct (hRoot arenaRoot aRoot bRoot h arena S source : ℕ) (left : Bool)
    (s : MachineState) (hp : s.pc=address (startBlock left))
    (hg : Globals hRoot arenaRoot aRoot bRoot s) (hn : NodeData h arena S s)
    (hsource : s.indices (inputRegister left)=source) (hSource : source+2*2^h ≤ arena) :
    ∃ticks final,execute dfsProgram ticks s=some final ∧
      final.pc=address (startBlock left+6) ∧
      (∀row,row<transformLength h →
        encoded (coefficientDim h) (fun i=>readComplex final.memory (target h arena left)
          (row*coefficientDim h+i))=
        NLAQuotientFFTOrthogonality.transform (transformLength h)
          ((quotientRoot ℂ (coefficientDim h))^(runtimeStep h)) (NLAQuotientProductDFSMemory.inputClasses h source s.memory) row) ∧
      (∀x,(x<target h arena left ∨ target h arena left+8*2^h ≤ x) ∧
        (x<arena+28*2^h ∨ arena+44*2^h ≤ x) → final.memory x=s.memory x) ∧
      (∀i,73000 ≤ i → final.indices i=s.indices i) ∧
      (∀i,10 ≤ i → final.registers i=s.registers i) ∧
      ticks ≤ 3000*2^h*(h+1) := by
 obtain ⟨ticks,final,packInput,packed,fftInput,fft,he,hpc,hPack,hPackMemory,hFFT,hFFTMemory,
   hCopy,hFrame,hIndex,hReal,hClock⟩:=
  spectrum_execution hRoot arenaRoot aRoot bRoot h arena S source left s hp hg hn hsource hSource
 refine ⟨ticks,final,he,hpc,?_,hFrame,hIndex,hReal,hClock⟩
 intro row hr
 have hc : ∀r,r<transformLength h → ∀i,i<coefficientDim h →
    readComplex final.memory (target h arena left) (r*coefficientDim h+i)=
    readComplex fft.memory (fft.indices 15) (r*coefficientDim h+i) :=
  fun r hri i hii=>hCopy _ (row_index_lt (transformLength h) (coefficientDim h) r i hri hii)
 have hm:=NLARootPackedForwardMeaning.shaped_packed_forward h source (target h arena left)
  (arena+28*2^h) (target h arena left) packInput packed fftInput fft final
   hPack hFFT hFFTMemory hc row hr
 unfold NLAQuotientProductDFSMemory.inputClasses
 simpa only [hPackMemory] using hm

end NLAQuotientProductDFSSpectrumMeaning
