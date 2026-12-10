module

public import SpectralRegularisation.Implementation.BrentKungRawModularProductCallerWork
public import SpectralRegularisation.Implementation.BrentKungRawModularProductRuntimeWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawModularProductRateExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree
 NLABrentKungRawModularProductProgram NLABrentKungRawModularProductGeometry
 NLABrentKungRawModularProductData NLABrentKungRawModularProductExecution
 NLABrentKungRawModularProductRuntime

theorem rawProductProgram_with_rate (a e NP NQ left right m B : ℕ) (ha : 0<a) (he : 0<e)
 (hLeft : left+2*NP≤B) (hRight : right+2*NQ≤B) (hModulus : m+2*(e+1)≤B)
 (p q M : Polynomial ℂ) (hp : p.degree<(NP : WithBot ℕ)) (hq : q.degree<(NQ : WithBot ℕ))
 (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=0) (hInputs : Inputs e NP NQ left right m B s)
 (hPWords : ∀ i<NP,readComplex s.memory left i=p.coeff i)
 (hQWords : ∀ i<NQ,readComplex s.memory right i=q.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory m i=M.coeff i) :
 ∃ ticks final,execute (rawProductProgram (2^a)) ticks s=some final ∧
   Halted (rawProductProgram (2^a)) final ∧ final.pc=address (2^a) 8 ∧
   final.indices 0=e ∧ final.indices 16=B ∧ final.indices 17=workspaceEnd (2^a) NP NQ e B ∧
   (∀ i<e,readComplex final.memory B i=((p*q)%M).coeff i) ∧
   (∀ x,(x<B ∨ workspaceEnd (2^a) NP NQ e B≤x) → final.memory x=s.memory x) ∧
   (∀ r,24200≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) ∧
   (ticks:ℝ)≤clockConstant a*((Nat.clog 2 (NP+NQ+(e+1)):ℝ)+2)*
     ((NP+NQ+(e+1):ℕ):ℝ)^NLAPolynomialClientRuntime.exponent a := by
 have hk : 2≤(2:ℕ)^a := by
   have h := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (show 1≤a by omega)
   simpa only [pow_one] using h
 obtain ⟨ticks,final,hRun,hHalt,hPc,hClock,hCount,hPointer,hEnd,hWords,hMemory,hIndices,hReals⟩ :=
   rawProductProgram_correct (2^a) e NP NQ left right m B hk he hLeft hRight hModulus p q M hp hq hM hDegree
     s hpc hInputs hPWords hQWords hMWords
 refine ⟨ticks,final,hRun,hHalt,hPc,hCount,hPointer,hEnd,hWords,hMemory,hIndices,hReals,?_⟩
 have hTicks : (ticks:ℝ)≤(rawClock (2^a) NP NQ e:ℝ) := by exact_mod_cast hClock
 exact hTicks.trans (rawClock_bound a NP NQ e ha he)

end NLABrentKungRawModularProductRateExecution
