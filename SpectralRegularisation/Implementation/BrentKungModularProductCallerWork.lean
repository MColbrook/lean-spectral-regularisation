module

public import SpectralRegularisation.Implementation.BrentKungModularProductExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularProductCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABrentKungModularProductProgram NLABrentKungModularProductExecution

theorem modularProductProgram_length (k : ℕ) :
    (modularProductProgram k).length=address k 5+1 := by
  rw [root_split k 5 (by decide)]
  have hAfter : afterBlocks k 5=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length k 5 (by decide)]
  rfl

theorem modularProductProgram_in_caller (before after : Program) (stop : Instruction)
    (k e a b m output B : ℕ) (hk : 2 ≤ k) (he : 0 < e)
    (hA : a+2*e ≤ B) (hB : b+2*e ≤ B)
    (hModulus : m+2*(e+1) ≤ B) (hOutput : output+2*e ≤ B)
    (p q M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (hp : p.degree < (e : WithBot ℕ)) (hq : q.degree < (e : WithBot ℕ))
    (s : MachineState) (hpc : s.pc=before.length)
    (hE : s.indices 2500=e) (hLeft : s.indices 2501=a) (hRight : s.indices 2502=b)
    (hMBase : s.indices 2503=m) (hOut : s.indices 2504=output) (hWork : s.indices 2505=B)
    (hPWords : ∀ i<e,readComplex s.memory a i=p.coeff i)
    (hQWords : ∀ i<e,readComplex s.memory b i=q.coeff i)
    (hMWords : ∀ i<e+1,readComplex s.memory m i=M.coeff i) :
    ∃ ticks final, execute (embedProgram before (modularProductProgram k) after stop) ticks s=some final ∧
      (embedProgram before (modularProductProgram k) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address k 5 ∧ ticks≤productClock k e ∧
      final.indices 0=e ∧ final.indices 16=output ∧ final.indices 2540=workspaceEnd k e B ∧
      (∀ i<e,readComplex final.memory output i=((p*q)%M).coeff i) ∧
      (∀ x,(x<output ∨ output+2*e≤x) →
        (x<B ∨ workspaceEnd k e B≤x) → final.memory x=s.memory x) ∧
      (∀ r,2560≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t,result,hRun,hHalt,hPc,hClock,hCount,hPointer,hEnd,hWords,hMemory,hIndices,hRegisters⟩ :=
    modularProductProgram_correct k e a b m output B hk he hA hB hModulus hOutput p q M hM hDegree hp hq
      initial rfl hE hLeft hRight hMBase hOut hWork hPWords hQWords hMWords
  have hStart : relocateState before.length initial=s := by
    change {s with pc := before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before (modularProductProgram k) after stop t initial result hRun
  rw [hStart] at hTrace
  exact ⟨t,relocateState before.length result,hTrace,
    embedProgram_halt_target before (modularProductProgram k) after stop result hHalt,
    by change before.length+result.pc=before.length+address k 5;rw [hPc],
    hClock,hCount,hPointer,hEnd,hWords,hMemory,hIndices,hRegisters⟩

end NLABrentKungModularProductCaller
