module

public import SpectralRegularisation.Implementation.BrentKungModularPowerCallsWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularPowerCopy
open DeterministicSpectralRegularisation NLAPolynomialDegree
 NLABrentKungModularPowerProgram NLABrentKungModularPowerCalls

theorem copy_coefficients (radix stage next e source output : ℕ) (hStage : stage<21)
 (hBlock : block radix stage=call radix stage next copyWordsProgram)
 (hSeparate : output+2*e≤source ∨ source+2*e≤output)
 (p : Polynomial ℂ) (s : MachineState) (hpc : s.pc=address radix stage)
 (hCount : s.indices 0=2*e) (hSource : s.indices 15=source) (hOutput : s.indices 16=output)
 (hWords : ∀ i<e,readComplex s.memory source i=p.coeff i) :
 ∃ ticks final,execute (powerProgram radix) ticks s=some final ∧ final.pc=address radix next ∧
   (∀ i<e,readComplex final.memory output i=p.coeff i) ∧
   (∀ x,(x<output ∨ output+2*e≤x) → final.memory x=s.memory x) ∧
   (∀ r,7≤r → final.indices r=s.indices r) ∧
   (∀ r,9≤r → final.registers r=s.registers r) ∧ ticks≤12*e+7 := by
 obtain ⟨ticks,final,he,hpc',hw,hm,hi,hr,ht⟩ :=
   copy_execution radix stage next (2*e) source output hStage hBlock s hpc hCount hSource hOutput hSeparate
 refine ⟨ticks,final,he,hpc',?_,hm,hi,hr,by omega⟩
 intro i hIndex
 calc
   readComplex final.memory output i=readComplex s.memory source i := by
     apply Complex.ext
     · exact hw (2*i) (by omega)
     · exact hw (2*i+1) (by omega)
   _=p.coeff i := hWords i hIndex

end NLABrentKungModularPowerCopy
