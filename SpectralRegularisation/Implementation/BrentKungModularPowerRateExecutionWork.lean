module

public import SpectralRegularisation.Implementation.BrentKungModularPowerCallerWork
public import SpectralRegularisation.Implementation.BrentKungModularPowerRuntimeWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularPowerRateExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree
 NLABrentKungModularPowerProgram NLABrentKungModularPowerData NLABrentKungModularPowerExecution
 NLABrentKungModularPowerClock NLABrentKungModularPowerRuntime

/-- This explicit fixed program and constant precede every runtime input.
The bounded exponent matches the root-saturation application. -/
theorem powerProgram_fixed_seven_with_rate (e exponent pbase mbase B : ℕ)
 (he : 0<e) (hExponent : exponent≤e+1)
 (hSource : pbase+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
 (p M : Polynomial ℂ) (hp : p.degree < (e : WithBot ℕ)) (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=0) (hInput : Inputs e exponent pbase mbase B s)
 (hPWords : ∀ i<e,readComplex s.memory pbase i=p.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
 ∃ ticks final,execute (powerProgram (2^7)) ticks s=some final ∧ Halted (powerProgram (2^7)) final ∧
   final.pc=address (2^7) 20 ∧ ticks≤powerClock (2^7) e exponent ∧
   (ticks:ℝ)≤clockConstant 7*((Nat.clog 2 (e+2):ℝ)+2)^2*(e:ℝ)^(8/7:ℝ) ∧
   final.indices 0=e ∧ final.indices 16=B ∧ final.indices 17=workspaceEnd (2^7) e B ∧
   (∀ i<e,readComplex final.memory B i=(p^exponent%M).coeff i) ∧
   (∀ x,(x<B ∨ workspaceEnd (2^7) e B≤x) → final.memory x=s.memory x) ∧
   (∀ r,22052≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) := by
 obtain ⟨ticks,final,hRun,hHalt,hPc,hClock,hCount,hPointer,hEnd,hWords,hMemory,hIndices,hReals⟩ :=
   powerProgram_correct (2^7) e exponent pbase mbase B (by decide) he hSource hModulus
     p M hp hM hDegree s hpc hInput hPWords hMWords
 have hReal : (ticks:ℝ)≤(powerClock (2^7) e exponent:ℝ) := by exact_mod_cast hClock
 exact ⟨ticks,final,hRun,hHalt,hPc,hClock,(hReal.trans (fixed_seven_bound e exponent he hExponent)),
   hCount,hPointer,hEnd,hWords,hMemory,hIndices,hReals⟩

end NLABrentKungModularPowerRateExecution
