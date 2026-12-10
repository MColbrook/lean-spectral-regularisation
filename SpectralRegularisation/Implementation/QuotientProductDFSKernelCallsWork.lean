module

public import SpectralRegularisation.Implementation.QuotientProductDFSCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSKernelCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls

theorem packing_call (entry next m width source output : ℕ) (hat : entry<40)
    (hBlock : block entry=call entry next NLAQuotientPolynomialPackingProgram.packingProgram)
    (s : MachineState) (hp : s.pc=address entry) (hm : s.indices 66000=m)
    (hw : s.indices 66001=width) (hs : s.indices 66002=source) (ho : s.indices 66003=output)
    (hsep : source+2*m*width ≤ output) :
    ∃ticks final,execute dfsProgram ticks s=some final ∧ final.pc=address next ∧
      NLAQuotientPolynomialPackingRoot.Result m width source output s final ∧
      ticks ≤ NLAQuotientPolynomialPackingLoop.packingClock m width+1 := by
 obtain ⟨ticks,z,he,hh,_hzpc,hr,ht⟩:=
  NLAQuotientPolynomialPackingRoot.packingProgram_correct m width source output
   {s with pc:=0} rfl hm hw hs ho hsep
 let final:=callResult entry next z
 refine ⟨ticks+1,final,execute_call entry next _ hat hBlock s z hp _ he hh,rfl,?_,by omega⟩
 exact ⟨hr.metadata,hr.values,hr.memoryFrame,hr.indexFrame,hr.realFrame⟩

theorem fft_call (entry next ell D shift source arena : ℕ) (hat : entry<40)
    (hBlock : block entry=call entry next NLAQuotientFFTActualProgram.code)
    (s : MachineState) (hp : s.pc=address entry) (he : s.indices 63000=ell)
    (hD : s.indices 63001=D) (hs : s.indices 63002=shift)
    (hsrc : s.indices 63003=source) (ha : s.indices 63004=arena)
    (hD0 : 0<D) (hroot : 0<ell → shift*2^(ell-1)=D)
    (hSource : source+NLAQuotientFFTInvariant.bufferSpan ell D ≤ arena) :
    ∃ticks final,execute dfsProgram ticks s=some final ∧ final.pc=address next ∧
      NLAQuotientFFTRoot.Result ell D shift source arena s final ∧
      ticks ≤ 300*(2^ell*D)*(ell+1)+1 := by
 obtain ⟨ticks,z,heRun,hh,ht,hr⟩:=
  NLAQuotientFFTRoot.code_correct ell D shift source arena {s with pc:=0} rfl
   he hD hs hsrc ha hD0 hroot hSource
 let final:=callResult entry next z
 have hc:=ht.trans (NLAQuotientFFTLoop.fftClock_le_volume ell D hD0)
 refine ⟨ticks+1,final,execute_call entry next _ hat hBlock s z hp _ heRun hh,rfl,?_,by omega⟩
 exact ⟨hr.length,hr.dimension,hr.stepWord,hr.arenaWord,hr.endWord,hr.endCopy,
  hr.outputPlace,hr.values,hr.memoryFrame,hr.indexFrame,hr.realFrame⟩

theorem copy_call (entry next count source output : ℕ) (hat : entry<40)
    (hBlock : block entry=call entry next NLAQuotientProductCopyOrSame.code)
    (s : MachineState) (hp : s.pc=address entry) (hc : s.indices 0=count)
    (hs : s.indices 16=source) (ho : s.indices 17=output) (hstride : s.indices 20=1)
    (hsep : source=output ∨ output+2*count ≤ source) :
    ∃ticks final,execute dfsProgram ticks s=some final ∧ final.pc=address next ∧
      (∀i,i<count → readComplex final.memory output i=readComplex s.memory source i) ∧
      (∀x,x<output ∨ output+2*count ≤ x → final.memory x=s.memory x) ∧
      (∀i,7 ≤ i → final.indices i=s.indices i) ∧
      (∀i,1 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 11*count+11 := by
 obtain ⟨ticks,z,he,hh,_hzpc,hv,hf,_hcount,hi,hr,ht⟩:=
  NLAQuotientProductCopyOrSame.code_correct count source output {s with pc:=0} rfl hc hs ho hstride hsep
 let final:=callResult entry next z
 refine ⟨ticks+1,final,execute_call entry next _ hat hBlock s z hp _ he hh,rfl,?_,hf,hi,hr,by omega⟩
 intro i hii
 change readComplex (callResult entry next z).memory output i=readComplex s.memory source i
 rw [callResult_memory]
 simpa only [NLAToomStridedGather.complexWord,readComplex] using hv i hii

end NLAQuotientProductDFSKernelCalls
