module

public import SpectralRegularisation.Implementation.BrentKungDiscriminantStationaryResultantWork

@[expose] public section
noncomputable section
namespace NLABrentKungDiscriminantProductCalls
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungDiscriminantProgram

/-- One of the three charged, ordinary padding copies in the final product
suffix. The frozen kernel ABI is target count0/source count1/pointers16,17. -/
theorem pad_trace (backend : UniformBackend) (b next P m source destination : ℕ)
 (hLocation : b=10 ∧ next=11 ∨ b=14 ∧ next=15 ∨ b=16 ∧ next=17)
 (p : Polynomial ℂ) (hp : p.degree<(m:WithBot ℕ)) (hm : m≤P)
 (hSep : m=0 ∨ destination+2*P≤source ∨ source+2*m≤destination)
 (s : MachineState) (hpc : s.pc=address backend 7 b)
 (hP : s.indices 0=P) (hM : s.indices 1=m) (hS : s.indices 16=source)
 (hD : s.indices 17=destination)
 (hWords : ∀ i<m,readComplex s.memory source i=p.coeff i) :
 ∃ ticks final,execute (discriminantProgram backend 7) ticks s=some final ∧
 final.pc=address backend 7 next ∧
 (∀ i<P,readComplex final.memory destination i=p.coeff i) ∧
 (∀ x,x<destination ∨ destination+2*P≤x → final.memory x=s.memory x) ∧
 (∀ r,34≤r → final.indices r=s.indices r) ∧
 (∀ r,1≤r → final.registers r=s.registers r) ∧ ticks≤19*P+28 := by
 obtain ⟨t,result,he,hh,hpcFinal,hOutput,ht⟩:=
   NLAPolynomialPadCopy.padCopyProgram_correct P m source destination p hm hSep
     {s with pc:=0} rfl hP hM hS hD hWords
 refine ⟨t+1,callResult backend 7 b next result,
   execute_call backend 7 b next NLAPolynomialPadCopy.padCopyProgram
     (by rcases hLocation with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
     (by rcases hLocation with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl)
     s result hpc t he hh,rfl,?_,hOutput.memory,hOutput.indices,hOutput.registers,by omega⟩
 intro i hi
 change readComplex result.memory destination i=p.coeff i
 simpa only [NLANewtonReciprocal.truncate_eq_self m p hp] using hOutput.coefficients i hi

/-- Both full polynomial products are concrete radix128 Toom executions,
with all source arrays read before the disjoint returned product/scratch. -/
theorem product_trace (backend : UniformBackend) (b next P a c output : ℕ)
 (hLocation : b=12 ∧ next=13 ∨ b=18 ∧ next=19)
 (hP : 0<P) (p q : Polynomial ℂ) (hp : p.degree<(P:WithBot ℕ)) (hq : q.degree<(P:WithBot ℕ))
 (hA : a+2*P≤output) (hC : c+2*P≤output)
 (s : MachineState) (hpc : s.pc=address backend 7 b)
 (hCount : s.indices 0=P) (hLeft : s.indices 15=a) (hRight : s.indices 16=c)
 (hOutput : s.indices 17=output) (hScratch : s.indices 18=output+4*P)
 (hWordsP : ∀ i<P,readComplex s.memory a i=p.coeff i)
 (hWordsQ : ∀ i<P,readComplex s.memory c i=q.coeff i) :
 ∃ ticks final,execute (discriminantProgram backend 7) ticks s=some final ∧
 final.pc=address backend 7 next ∧
 (∀ i<2*P-1,readComplex final.memory output i=(p*q).coeff i) ∧
 (∀ x,x<output ∨ output+4*P+67*128*P≤x → final.memory x=s.memory x) ∧
 (∀ r,1024≤r → final.indices r=s.indices r) ∧
 (∀ r,32≤r → final.registers r=s.registers r) ∧ ticks≤NLAToomRootExecution.rootClock 128 P+1 := by
 obtain ⟨t,result,he,hh,hpcFinal,hw,hm,hi,hr,ht⟩:=
   NLAToomRootExecution.root_execution 128 P a c output (by decide) hP p q hp hq (Or.inl hA) (Or.inl hC)
     {s with pc:=0} rfl hCount hLeft hRight hOutput hScratch hWordsP hWordsQ
 exact ⟨t+1,callResult backend 7 b next result,
   execute_call backend 7 b next (NLAToomRootProgram.rootProgram 128)
     (by rcases hLocation with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
     (by rcases hLocation with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl)
     s result hpc t he hh,rfl,hw,hm,hi,hr,by omega⟩

end NLABrentKungDiscriminantProductCalls
