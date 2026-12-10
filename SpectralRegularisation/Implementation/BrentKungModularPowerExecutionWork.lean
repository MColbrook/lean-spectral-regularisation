module

public import SpectralRegularisation.Implementation.BrentKungModularPowerInitializationWork
public import SpectralRegularisation.Implementation.BrentKungModularPowerLoopWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularPowerExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree
 NLABrentKungModularPowerProgram NLABrentKungModularPowerData NLABrentKungModularPowerSemantics
 NLABrentKungModularPowerInitialization NLABrentKungModularPowerLoop NLABrentKungModularPowerClock

/-- Ordinary reduced base and monic modulus words are the polynomial inputs.
The accumulator, binary quotients, products, remainders and all traces are derived. -/
theorem powerProgram_correct (radix e exponent pbase mbase B : ℕ)
 (hk : 2≤radix) (he : 0<e) (hSource : pbase+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
 (p M : Polynomial ℂ) (hp : p.degree < (e : WithBot ℕ)) (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=0) (hInput : Inputs e exponent pbase mbase B s)
 (hPWords : ∀ i<e,readComplex s.memory pbase i=p.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
 ∃ ticks final,execute (powerProgram radix) ticks s=some final ∧ Halted (powerProgram radix) final ∧
   final.pc=address radix 20 ∧ ticks≤powerClock radix e exponent ∧
   final.indices 0=e ∧ final.indices 16=B ∧ final.indices 17=workspaceEnd radix e B ∧
   (∀ i<e,readComplex final.memory B i=(p^exponent%M).coeff i) ∧
   (∀ x,(x<B ∨ workspaceEnd radix e B≤x) → final.memory x=s.memory x) ∧
   (∀ r,22052≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) := by
 obtain ⟨ti,ready,hInit,hReadyPc,hInv,hInitClock⟩ :=
   initialization_trace radix e exponent pbase mbase B he hSource hModulus p M hp s hpc hInput hPWords hMWords
 obtain ⟨tl,final,hLoop,hHalt,hPc,hLoopClock,hCount,hPointer,hEnd,hWords,hMemory,hIndices,hReals⟩ :=
   loop_trace radix e exponent pbase mbase B exponent hk he hModulus M 1 p hM hDegree s ready hReadyPc hInv
 refine ⟨ti+tl,final,?_,hHalt,hPc,?_,hCount,hPointer,hEnd,?_,hMemory,hIndices,hReals⟩
 · rw [execute_add,hInit,Option.bind_some,hLoop]
 · dsimp [powerClock]
   omega
 · rw [binaryResult_one e exponent he M p hM hDegree] at hWords
   exact hWords

theorem original_words_preserved (radix e pbase mbase B : ℕ)
 (s final : MachineState) (hSource : pbase+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
 (hMemory : ∀ x,(x<B ∨ workspaceEnd radix e B≤x) → final.memory x=s.memory x) :
 (∀ i<e,readComplex final.memory pbase i=readComplex s.memory pbase i) ∧
 (∀ i<e+1,readComplex final.memory mbase i=readComplex s.memory mbase i) := by
 constructor
 · intro i hi
   obtain ⟨hRe,hIm⟩ := original_word_below_arena e pbase B i hSource hi
   exact NLAPolynomialPadCopy.readComplex_congr pbase i
     (hMemory _ (Or.inl hRe)) (hMemory _ (Or.inl hIm))
 · intro i hi
   obtain ⟨hRe,hIm⟩ := original_word_below_arena (e+1) mbase B i hModulus hi
   exact NLAPolynomialPadCopy.readComplex_congr mbase i
     (hMemory _ (Or.inl hRe)) (hMemory _ (Or.inl hIm))

end NLABrentKungModularPowerExecution
