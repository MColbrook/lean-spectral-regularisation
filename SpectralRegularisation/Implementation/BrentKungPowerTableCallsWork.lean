module

public import SpectralRegularisation.Implementation.BrentKungPowerTableSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerTableCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLABrentKungPowerTableProgram NLABrentKungPowerTableSetup Polynomial

theorem zero_trace (radix words base : ℕ) (s : MachineState)
    (hpc : s.pc=address radix 1) (hCount : s.indices 0=words)
    (hBase : s.indices 16=base) :
    ∃ ticks final,execute (powerTableProgram radix) ticks s=some final ∧
      final.pc=address radix 2 ∧
      (∀ i<words,final.memory (base+i)=0) ∧
      (∀ x,(x<base ∨ base+words≤x) → final.memory x=s.memory x) ∧
      (∀ r,4≤r → final.indices r=s.indices r) ∧
      (∀ r,1≤r → final.registers r=s.registers r) ∧ ticks≤4*words+6 := by
  obtain ⟨t,result,he,hh,hp,hw,hm,hc,hi,hr,ht⟩ :=
    NLAZeroWordArray.zeroProgram_correct words base {s with pc := 0} rfl hCount hBase
  refine ⟨t+1,callResult radix 1 2 result,
    execute_call radix 1 2 NLAZeroWordArray.zeroProgram (by decide) rfl s result hpc t he hh,
    rfl,hw,hm,hi,hr,by omega⟩

theorem one_trace (radix e base : ℕ) (s : MachineState)
    (hpc : s.pc=address radix 3) (he : 0<e) (hBase : s.indices 15=base)
    (hZero : ∀ i<e,readComplex s.memory base i=0) :
    ∃ final,execute (powerTableProgram radix) 3 s=some final ∧
      final.pc=address radix 4 ∧
      (∀ i<e,readComplex final.memory base i=(1 : Polynomial ℂ).coeff i) ∧
      (∀ x,x≠base → final.memory x=s.memory x) ∧
      (∀ r,final.indices r=s.indices r) ∧
      (∀ r,1≤r → final.registers r=s.registers r) := by
  let result := oneState {s with pc := 0}
  refine ⟨callResult radix 3 4 result,
    execute_call radix 3 4 oneProgram (by decide) rfl s result hpc 2
      (one_execute {s with pc := 0} rfl) (one_halted _),rfl,?_,?_,fun _ => rfl,?_⟩
  · exact one_row e base {s with pc := 0} he hBase hZero
  · intro x hx
    exact one_memory_outside {s with pc := 0} x (by simpa only [hBase] using hx)
  · intro r hr
    change Function.update s.registers 0 1 r=s.registers r
    exact Function.update_of_ne (by omega) _ _

theorem product_trace (radix e a b m output B : ℕ) (hk : 2≤radix) (he : 0<e)
    (hA : a+2*e≤B) (hB : b+2*e≤B)
    (hModulus : m+2*(e+1)≤B) (hOutput : output+2*e≤B)
    (p q M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (hp : p.degree<(e : WithBot ℕ)) (hq : q.degree<(e : WithBot ℕ))
    (s : MachineState) (hpc : s.pc=address radix 6)
    (hE : s.indices 2500=e) (hLeft : s.indices 2501=a) (hRight : s.indices 2502=b)
    (hMBase : s.indices 2503=m) (hOut : s.indices 2504=output) (hWork : s.indices 2505=B)
    (hPWords : ∀ i<e,readComplex s.memory a i=p.coeff i)
    (hQWords : ∀ i<e,readComplex s.memory b i=q.coeff i)
    (hMWords : ∀ i<e+1,readComplex s.memory m i=M.coeff i) :
    ∃ ticks final,execute (powerTableProgram radix) ticks s=some final ∧
      final.pc=address radix 7 ∧
      (∀ i<e,readComplex final.memory output i=((p*q)%M).coeff i) ∧
      (∀ x,(x<output ∨ output+2*e≤x) →
        (x<B ∨ NLABrentKungModularProductProgram.workspaceEnd radix e B≤x) →
        final.memory x=s.memory x) ∧
      (∀ r,2560≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) ∧
      ticks≤NLABrentKungModularProductProgram.productClock radix e+1 := by
  obtain ⟨t,result,hRun,hHalt,hPc,hClock,hCount,hDest,hEnd,hWords,hMemory,hIndices,hRegisters⟩ :=
    NLABrentKungModularProductExecution.modularProductProgram_correct radix e a b m output B hk he
      hA hB hModulus hOutput p q M hM hDegree hp hq {s with pc := 0} rfl
      hE hLeft hRight hMBase hOut hWork hPWords hQWords hMWords
  refine ⟨t+1,callResult radix 6 7 result,
    execute_call radix 6 7 (NLABrentKungModularProductProgram.modularProductProgram radix)
      (by decide) rfl s result hpc t hRun hHalt,rfl,hWords,hMemory,hIndices,hRegisters,by omega⟩

end NLABrentKungPowerTableCalls
