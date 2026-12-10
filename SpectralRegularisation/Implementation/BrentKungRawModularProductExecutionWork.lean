module

public import SpectralRegularisation.Implementation.BrentKungRawModularProductInitializationWork
public import SpectralRegularisation.Implementation.BrentKungRawModularProductFinishWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawModularProductExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree
 NLABrentKungRawModularProductProgram NLABrentKungRawModularProductGeometry
 NLABrentKungRawModularProductData NLABrentKungRawModularProductInitialization
 NLABrentKungRawModularProductPair NLABrentKungRawModularProductFinish

def rawClock (radix NP NQ e : ℕ) : ℕ :=
 NLAPolynomialRemainderNodeCalls.divisionClock radix NP (e+1) e+
 NLAPolynomialRemainderNodeCalls.divisionClock radix NQ (e+1) e+
 38*e+NLABrentKungModularProductProgram.productClock radix e+150

/-- Unrestricted ordinary operands are reduced by executed division calls;
the fixed product code then multiplies those remainders. All temporary tables,
addresses and traces are derived by the program. -/
theorem rawProductProgram_correct (radix e NP NQ a b m B : ℕ) (hk : 2≤radix) (he : 0<e)
 (hA : a+2*NP≤B) (hB : b+2*NQ≤B) (hModulus : m+2*(e+1)≤B)
 (p q M : Polynomial ℂ) (hp : p.degree<(NP : WithBot ℕ)) (hq : q.degree<(NQ : WithBot ℕ))
 (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=0) (hInputs : Inputs e NP NQ a b m B s)
 (hPWords : ∀ i<NP,readComplex s.memory a i=p.coeff i)
 (hQWords : ∀ i<NQ,readComplex s.memory b i=q.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory m i=M.coeff i) :
 ∃ ticks final,execute (rawProductProgram radix) ticks s=some final ∧
   Halted (rawProductProgram radix) final ∧ final.pc=address radix 8 ∧ ticks≤rawClock radix NP NQ e ∧
   final.indices 0=e ∧ final.indices 16=B ∧ final.indices 17=workspaceEnd radix NP NQ e B ∧
   (∀ i<e,readComplex final.memory B i=((p*q)%M).coeff i) ∧
   (∀ x,(x<B ∨ workspaceEnd radix NP NQ e B≤x) → final.memory x=s.memory x) ∧
   (∀ r,24200≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) := by
 obtain ⟨initial,heInitial,hInitialPc,hInitialCache,hInitialMemory,hInitialReals,hInitialIndices⟩ :=
   initialization radix e NP NQ a b m B s hpc hInputs
 obtain ⟨tp,pair,hePair,hPairPc,hPairCache,hLeftWords,hRightWords,hPairMemory,hPairIndices,hPairReals,hPairClock⟩ :=
   pair_prefix radix e NP NQ a b m B hk hA hB hModulus p q M hp hq hM hDegree
     initial hInitialPc hInitialCache
     (by simpa only [hInitialMemory] using hPWords) (by simpa only [hInitialMemory] using hQWords)
     (by simpa only [hInitialMemory] using hMWords)
 have hMPair (i : ℕ) (hi : i<e+1) : readComplex pair.memory m i=M.coeff i := by
   rw [NLAPolynomialPadCopy.readComplex_congr m i
     (hPairMemory _ (Or.inl (by omega))) (hPairMemory _ (Or.inl (by omega))),hInitialMemory]
   exact hMWords i hi
 obtain ⟨ts,final,heFinal,hFinalPc,hCount,hPointer,hEnd,hWords,hFinalMemory,hFinalIndices,hFinalReals,hFinalClock⟩ :=
   product_suffix radix e NP NQ a b m B hk he hModulus p q M hM hDegree pair hPairPc hPairCache
     hLeftWords hRightWords hMPair
 refine ⟨18+tp+ts,final,?_,root_halted radix final hFinalPc,hFinalPc,?_,
   hCount,hPointer,hEnd,hWords,?_,?_,?_⟩
 · rw [execute_add,execute_add,heInitial,Option.bind_some,hePair,Option.bind_some,heFinal]
 · unfold rawClock
   omega
 · intro x hx
   have hPairFrame : x<B ∨ productArena radix NP NQ e B≤x :=
     hx.imp id (fun h => (ordered_buffers radix NP NQ e B).2.2.2.trans h)
   rw [hFinalMemory x hx,hPairMemory x hPairFrame,hInitialMemory]
 · intro r hr
   exact (hFinalIndices r hr).trans ((hPairIndices r hr).trans (hInitialIndices r hr))
 · intro r hr
   exact (hFinalReals r hr).trans ((hPairReals r hr).trans (congrFun hInitialReals r))

end NLABrentKungRawModularProductExecution
