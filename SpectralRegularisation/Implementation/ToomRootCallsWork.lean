module

/- Actual capacity, ordinary padding and crop-copy calls in the root program. -/
public import SpectralRegularisation.Implementation.ToomRootControllerWork

@[expose] public section

noncomputable section
namespace NLAToomRootCalls
open DeterministicSpectralRegularisation NLAToomRootProgram NLAPolynomialDegree

theorem capacity_execution (k count : ℕ) (hk : 2 ≤ k) (s : MachineState)
    (hpc : s.pc = address k 1) (hTarget : s.indices 1004 = count) :
    ∃ final, execute (rootProgram k) (3*Nat.clog k count+5+1) s = some final ∧
      final.pc = address k 2 ∧ final.indices 64 = NLAFixedArityToom.paddedCount k count ∧
      final.indices 65 = Nat.clog k count ∧ count ≤ final.indices 64 ∧
      final.indices 64 < k*max 1 count ∧ final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ r, r ∉ [64,65,66,67] → final.indices r = s.indices r) := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨result,he,hh,hp,h64,h65,hLower,hUpper,hm,hr,hi,ht⟩ :=
    NLAToomRadixCapacity.capacityProgram_correct k count hk source rfl hTarget
  let final := callResult k 1 2 result
  exact ⟨final,execute_call k 1 2 (NLAToomRadixCapacity.capacityProgram k) (by decide) rfl
    s result hpc (3*Nat.clog k count+5) he hh,rfl,h64,h65,hLower,hUpper,hm,hr,hi⟩

theorem pad_execution (k b next N count source destination : ℕ) (hb : b < 11)
    (hBlock : block k b = call k b next NLAPolynomialPadCopy.padCopyProgram)
    (p : Polynomial ℂ) (hDegree : p.degree < (count : WithBot ℕ)) (hCountLe : count ≤ N)
    (hSeparate : count = 0 ∨ destination+2*N ≤ source ∨ source+2*count ≤ destination)
    (s : MachineState) (hpc : s.pc = address k b) (hN : s.indices 0 = N)
    (hCount : s.indices 1 = count) (hSource : s.indices 16 = source)
    (hDestination : s.indices 17 = destination)
    (hWords : ∀ i < count, readComplex s.memory source i = p.coeff i) :
    ∃ steps final, execute (rootProgram k) steps s = some final ∧ final.pc = address k next ∧
      (∀ i < N, readComplex final.memory destination i = p.coeff i) ∧
      (∀ a, a < destination ∨ destination+2*N ≤ a → final.memory a = s.memory a) ∧
      (∀ r, 34 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 1 ≤ r → final.registers r = s.registers r) ∧ steps ≤ 19*N+28 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t,result,he,hh,hp,hOutput,ht⟩ :=
    NLAPolynomialPadCopy.padCopyProgram_correct N count source destination p hCountLe hSeparate initial rfl
      hN hCount hSource hDestination hWords
  have hCoefficients := hOutput.coefficients
  rw [NLANewtonReciprocal.truncate_eq_self count p hDegree] at hCoefficients
  let final := callResult k b next result
  refine ⟨t+1,final,execute_call k b next NLAPolynomialPadCopy.padCopyProgram hb hBlock
    s result hpc t he hh,rfl,hCoefficients,hOutput.memory,hOutput.indices,hOutput.registers,by omega⟩

theorem copy_execution (k count source destination : ℕ) (s : MachineState)
    (hpc : s.pc = address k 9) (hCount : s.indices 0 = count)
    (hSource : s.indices 15 = source) (hDestination : s.indices 16 = destination)
    (hSeparate : destination+count ≤ source ∨ source+count ≤ destination) :
    ∃ steps final, execute (rootProgram k) steps s = some final ∧ final.pc = address k 10 ∧
      (∀ i < count, final.memory (destination+i) = s.memory (source+i)) ∧
      (∀ a, a < destination ∨ destination+count ≤ a → final.memory a = s.memory a) ∧
      (∀ r, 7 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 9 ≤ r → final.registers r = s.registers r) ∧ steps ≤ 6*count+7 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨steps,result,he,hh,hw,hf,hN,hi,ht⟩ :=
    copyWordsProgram_correct count source destination initial rfl hCount hSource hDestination hSeparate
  have hr := NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 9 steps initial result
    NLAToomDFSChildCopy.copyWords_real_writes he
  exact ⟨steps+1,callResult k 9 10 result,
    execute_call k 9 10 copyWordsProgram (by decide) rfl s result hpc steps he hh,
    rfl,hw,hf,hi,hr,by omega⟩

end NLAToomRootCalls
