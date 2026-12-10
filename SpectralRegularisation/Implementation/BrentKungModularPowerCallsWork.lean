module

public import SpectralRegularisation.Implementation.BrentKungModularPowerSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularPowerCalls
open DeterministicSpectralRegularisation NLARealRegisterFrames NLAPolynomialDegree
 NLABrentKungModularPowerProgram NLABrentKungModularPowerSetup

theorem copy_execution (k b next count source destination : ℕ) (hb : b < 21)
    (hBlock : block k b = call k b next copyWordsProgram) (s : MachineState)
    (hpc : s.pc = address k b) (hCount : s.indices 0 = count)
    (hSource : s.indices 15 = source) (hDestination : s.indices 16 = destination)
    (hSeparate : destination+count ≤ source ∨ source+count ≤ destination) :
    ∃ steps final, execute (powerProgram k) steps s = some final ∧ final.pc = address k next ∧
      (∀ i < count, final.memory (destination+i) = s.memory (source+i)) ∧
      (∀ a, a < destination ∨ destination+count ≤ a → final.memory a = s.memory a) ∧
      (∀ r, 7 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 9 ≤ r → final.registers r = s.registers r) ∧ steps ≤ 6*count+7 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨steps,result,he,hh,hw,hf,hN,hi,ht⟩ :=
    copyWordsProgram_correct count source destination initial rfl hCount hSource hDestination hSeparate
  have hr := execute_keeps_large_reals copyWordsProgram 9 steps initial result NLAToomDFSChildCopy.copyWords_real_writes he
  refine ⟨steps+1,callResult k b next result,
    execute_call k b next copyWordsProgram hb hBlock s result hpc steps he hh,rfl,
    hw,hf,hi,hr,by omega⟩

theorem zero_trace (radix words base : ℕ) (s : MachineState)
    (hpc : s.pc=address radix 3) (hCount : s.indices 0=words)
    (hBase : s.indices 16=base) :
    ∃ ticks final,execute (powerProgram radix) ticks s=some final ∧
      final.pc=address radix 4 ∧
      (∀ i<words,final.memory (base+i)=0) ∧
      (∀ x,(x<base ∨ base+words≤x) → final.memory x=s.memory x) ∧
      (∀ r,4≤r → final.indices r=s.indices r) ∧
      (∀ r,1≤r → final.registers r=s.registers r) ∧ ticks≤4*words+6 := by
  obtain ⟨t,result,he,hh,hp,hw,hm,hc,hi,hr,ht⟩ :=
    NLAZeroWordArray.zeroProgram_correct words base {s with pc := 0} rfl hCount hBase
  refine ⟨t+1,callResult radix 3 4 result,
    execute_call radix 3 4 NLAZeroWordArray.zeroProgram (by decide) rfl s result hpc t he hh,
    rfl,hw,hm,hi,hr,by omega⟩

theorem one_trace (radix e base : ℕ) (s : MachineState)
    (hpc : s.pc=address radix 5) (he : 0<e) (hBase : s.indices 15=base)
    (hZero : ∀ i<e,readComplex s.memory base i=0) :
    ∃ final,execute (powerProgram radix) 3 s=some final ∧
      final.pc=address radix 6 ∧
      (∀ i<e,readComplex final.memory base i=(1 : Polynomial ℂ).coeff i) ∧
      (∀ x,x≠base → final.memory x=s.memory x) ∧
      (∀ r,final.indices r=s.indices r) ∧
      (∀ r,1≤r → final.registers r=s.registers r) := by
  let result := NLABrentKungPowerTableSetup.oneState {s with pc := 0}
  refine ⟨callResult radix 5 6 result,
    execute_call radix 5 6 NLABrentKungPowerTableProgram.oneProgram (by decide) rfl s result hpc 2
      (NLABrentKungPowerTableSetup.one_execute {s with pc := 0} rfl) (NLABrentKungPowerTableSetup.one_halted _),rfl,?_,?_,fun _ => rfl,?_⟩
  · exact NLABrentKungPowerTableSetup.one_row e base {s with pc := 0} he hBase hZero
  · intro x hx
    exact NLABrentKungPowerTableSetup.one_memory_outside {s with pc := 0} x (by simpa only [hBase] using hx)
  · intro r hr
    change Function.update s.registers 0 1 r=s.registers r
    exact Function.update_of_ne (by omega) _ _

theorem quotient_trace (radix n : ℕ) (s : MachineState)
 (hpc : s.pc=address radix 8) (hInput : s.indices 64=n) :
 ∃ final,execute (powerProgram radix) (3*(n/2)+6) s=some final ∧
   final.pc=address radix 9 ∧ final.indices 66=n/2 ∧ final.indices 69=n%2 ∧
   final.memory=s.memory ∧ final.registers=s.registers ∧
   (∀ r,r≠66 → r≠67 → r≠68 → r≠69 → final.indices r=s.indices r) := by
 obtain ⟨result,he,hh,hp,hHalf,hBit,hm,hr,hi⟩ :=
   NLAFixedNaturalQuotient.quotientProgram_correct 2 (n/2) (n%2) (by decide)
     (Nat.mod_lt n (by decide)) {s with pc := 0} rfl (by rw [hInput];omega)
 refine ⟨callResult radix 8 9 result,?_,rfl,hHalf,hBit,hm,hr,hi⟩
 exact execute_call radix 8 9 (NLAFixedNaturalQuotient.quotientProgram 2)
   (by decide) rfl s result hpc (3*(n/2)+5) he hh

theorem product_trace (radix stage next e a b m output B : ℕ) (hStage : stage < 21)
    (hBlock : block radix stage=call radix stage next (NLABrentKungModularProductProgram.modularProductProgram radix)) (hk : 2≤radix) (he : 0<e)
    (hA : a+2*e≤B) (hB : b+2*e≤B)
    (hModulus : m+2*(e+1)≤B) (hOutput : output+2*e≤B)
    (p q M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (hp : p.degree<(e : WithBot ℕ)) (hq : q.degree<(e : WithBot ℕ))
    (s : MachineState) (hpc : s.pc=address radix stage)
    (hE : s.indices 2500=e) (hLeft : s.indices 2501=a) (hRight : s.indices 2502=b)
    (hMBase : s.indices 2503=m) (hOut : s.indices 2504=output) (hWork : s.indices 2505=B)
    (hPWords : ∀ i<e,readComplex s.memory a i=p.coeff i)
    (hQWords : ∀ i<e,readComplex s.memory b i=q.coeff i)
    (hMWords : ∀ i<e+1,readComplex s.memory m i=M.coeff i) :
    ∃ ticks final,execute (powerProgram radix) ticks s=some final ∧
      final.pc=address radix next ∧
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
  refine ⟨t+1,callResult radix stage next result,
    execute_call radix stage next (NLABrentKungModularProductProgram.modularProductProgram radix)
      hStage hBlock s result hpc t hRun hHalt,rfl,hWords,hMemory,hIndices,hRegisters,by omega⟩

end NLABrentKungModularPowerCalls
