module

public import SpectralRegularisation.Implementation.QuotientProductWrapperCallsWork
public import SpectralRegularisation.Implementation.QuotientProductDFSRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductWrapperKernels
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientProductWrapperProgram NLAQuotientProductWrapperCalls

theorem capacity_call (P : ℕ) (s : MachineState) (hp : s.pc=address 2)
    (hP : s.indices 1004=P) :
    ∃f,execute wrapperProgram (3*Nat.clog 2 P+6) s=some f ∧ f.pc=address 3 ∧
      f.indices 64=NLAFixedArityToom.paddedCount 2 P ∧ f.indices 65=Nat.clog 2 P ∧
      P ≤ f.indices 64 ∧ f.indices 64<2*max 1 P ∧ f.memory=s.memory ∧
      f.registers=s.registers ∧ (∀i,76000 ≤ i → f.indices i=s.indices i) := by
 obtain ⟨z,he,hh,hpc,h64,h65,hcover,hupper,hm,hr,hi,ht⟩ :=
  NLAToomRadixCapacity.capacityProgram_correct 2 P (by decide) {s with pc:=0} rfl hP
 let f:=callResult 2 3 z
 have hec:=execute_call 2 3 (NLAToomRadixCapacity.capacityProgram 2)
  (by decide) rfl s z hp _ he hh
 refine ⟨f,?_,rfl,h64,h65,hcover,hupper,hm,hr,?_⟩
 · convert hec using 1 <;> omega
 · intro i hii
   apply hi i
   intro hmem
   have hcases : i=64 ∨ i=65 ∨ i=66 ∨ i=67 := by simpa using hmem
   omega

theorem pad_call (entry next N P source target : ℕ) (hat : entry<14)
    (hblock : block entry=call entry next NLAPolynomialPadCopy.padCopyProgram)
    (p : Polynomial ℂ) (s : MachineState) (hp : s.pc=address entry)
    (hN : P ≤ N) (hsep : target+2*N ≤ source ∨ source+2*P ≤ target)
    (h0 : s.indices 0=N) (h1 : s.indices 1=P)
    (hs : s.indices 16=source) (ht : s.indices 17=target)
    (hwords : ∀i,i<P → readComplex s.memory source i=p.coeff i) :
    ∃ticks f,execute wrapperProgram ticks s=some f ∧ f.pc=address next ∧
      NLAPolynomialPadCopy.PadCopyOutput N P source target p s f ∧ ticks ≤ 19*N+28 := by
 obtain ⟨ticks,z,he,hh,hpc,hr,hclock⟩ :=
  NLAPolynomialPadCopy.padCopyProgram_correct N P source target p hN
   (Or.inr hsep) {s with pc:=0} rfl h0 h1 hs ht hwords
 let f:=callResult entry next z
 have hec:=execute_call entry next NLAPolynomialPadCopy.padCopyProgram
  hat hblock s z hp ticks he hh
 refine ⟨ticks+1,f,hec,rfl,?_,by omega⟩
 constructor
 · simpa only [f,callResult_memory] using hr.coefficients
 · simpa only [f,callResult_memory] using hr.sourceWords
 · simpa only [f,callResult_memory] using hr.memory
 · simpa only [f,callResult_indices] using hr.count
 · simpa only [f,callResult_indices] using hr.sourceBase
 · simpa only [f,callResult_indices] using hr.destinationBase
 · simpa only [f,callResult_indices] using hr.indices
 · simpa only [f,callResult_reals] using hr.registers

theorem dfs_call (h arena a b : ℕ) (s : MachineState) (hp : s.pc=address 9)
    (hh : s.indices 73100=h) (ha : s.indices 73102=arena)
    (hl : s.indices 73104=a) (hright : s.indices 73105=b)
    (hA : a+2*2^h ≤ arena) (hB : b+2*2^h ≤ arena) :
    ∃ticks f,execute wrapperProgram ticks s=some f ∧ f.pc=address 10 ∧
      NLAQuotientProductDFSRoot.Result h arena a b s f ∧
      ticks ≤ (6*NLAQuotientProductDFSClock.localConstant+32)*2^h*(h+1)^3+1 := by
 obtain ⟨ticks,z,he,hhz,hr,hclock⟩ :=
  NLAQuotientProductDFSRoot.dfsProgram_correct h arena a b {s with pc:=0}
   rfl hh ha hl hright hA hB
 let f:=callResult 9 10 z
 have hec:=execute_call 9 10 NLAQuotientProductDFSProgram.dfsProgram
  (by decide) rfl s z hp ticks he hhz
 refine ⟨ticks+1,f,hec,rfl,?_,by omega⟩
 constructor
 · simpa only [f,callResult_indices] using hr.metadata
 · simpa only [f,callResult_memory] using hr.values
 · simpa only [f,callResult_memory] using hr.memoryFrame
 · simpa only [f,callResult_indices] using hr.indexFrame
 · simpa only [f,callResult_reals] using hr.realFrame

theorem copy_call (count source target : ℕ) (s : MachineState) (hp : s.pc=address 11)
    (hc : s.indices 0=count) (hs : s.indices 16=source) (ht : s.indices 17=target)
    (hstride : s.indices 20=1) (hsep : source=target ∨ target+2*count ≤ source) :
    ∃ticks f,execute wrapperProgram ticks s=some f ∧ f.pc=address 12 ∧
      (∀i,i<count → readComplex f.memory target i=readComplex s.memory source i) ∧
      (∀x,x<target ∨ target+2*count ≤ x → f.memory x=s.memory x) ∧
      (∀i,7 ≤ i → f.indices i=s.indices i) ∧
      (∀i,1 ≤ i → f.registers i=s.registers i) ∧ ticks ≤ 11*count+11 := by
 obtain ⟨ticks,z,he,hh,hpc,hv,hm,hcount,hi,hr,hclock⟩ :=
  NLAQuotientProductCopyOrSame.code_correct count source target {s with pc:=0}
   rfl hc hs ht hstride hsep
 let f:=callResult 11 12 z
 have hec:=execute_call 11 12 NLAQuotientProductCopyOrSame.code
  (by decide) rfl s z hp ticks he hh
 refine ⟨ticks+1,f,hec,rfl,?_,hm,hi,hr,by omega⟩
 intro i hii
 simpa only [f,callResult_memory,NLAToomStridedGather.complexWord,readComplex] using hv i hii

end NLAQuotientProductWrapperKernels
