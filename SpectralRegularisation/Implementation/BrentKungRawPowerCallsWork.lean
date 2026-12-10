module

public import SpectralRegularisation.Implementation.BrentKungRawPowerSetupWork
public import SpectralRegularisation.Implementation.BrentKungRawPowerGeometryWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawPowerCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode NLARealRegisterFrames
 NLABrentKungRawPowerProgram NLABrentKungRawPowerSetup NLABrentKungRawPowerGeometry

theorem copy_execution (k b next count source destination : ℕ) (hb : b < 12)
    (hBlock : block k b = call k b next copyWordsProgram) (s : MachineState)
    (hpc : s.pc = address k b) (hCount : s.indices 0 = count)
    (hSource : s.indices 15 = source) (hDestination : s.indices 16 = destination)
    (hSeparate : destination+count ≤ source ∨ source+count ≤ destination) :
    ∃ steps final, execute (rawPowerProgram k) steps s = some final ∧ final.pc = address k next ∧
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

theorem normalization_trace (radix N base : ℕ) (p : Polynomial ℂ)
 (s : MachineState) (hpc : s.pc=address radix 3)
 (hCount : s.indices 0=N) (hBase : s.indices 15=base) (hp : p.degree < (N : WithBot ℕ))
 (hWords : ∀ i<N,readComplex s.memory base i=p.coeff i) :
 ∃ ticks final,execute (rawPowerProgram radix) ticks s=some final ∧
   final.pc=address radix 4 ∧ NLAPolynomialNormalization.NormalizationOutput N base p s final ∧
   ticks≤30*N+19 := by
 obtain ⟨ticks,result,hRun,hHalt,hPc,hOutput,hClock⟩ :=
   NLAPolynomialNormalization.normalizationProgram_correct N base p {s with pc := 0} rfl hCount hBase hp hWords
 refine ⟨ticks+1,callResult radix 3 4 result,
   execute_call radix 3 4 NLAPolynomialNormalization.normalizationProgram (by decide) rfl s result hpc ticks hRun hHalt,
   rfl,?_,by omega⟩
 exact ⟨hOutput.degree,hOutput.count,hOutput.count_le,hOutput.leading,hOutput.coefficients,
   hOutput.support,hOutput.monic,hOutput.recovery,hOutput.memory,hOutput.input_count,hOutput.indices,hOutput.registers⟩

theorem remainder_trace (radix NW NV e source mbase output W B : ℕ) (hk : 2≤radix)
 (hCount : e+1≤NW) (hPBefore : source+2*NV≤W) (hQBefore : mbase+2*(e+1)≤W)
 (hOutBefore : output+2*e≤W) (hWork : W=nodeArena NW e B)
 (p M : Polynomial ℂ) (hp : p.degree < (NV : WithBot ℕ)) (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=address radix 7)
 (hN : s.indices 2300=NV) (hUq : s.indices 2301=e+1) (hP : s.indices 2302=source)
 (hQ : s.indices 2303=mbase) (hW : s.indices 2304=W) (hCapacity : s.indices 2305=e)
 (hOutput : s.indices 2306=output)
 (hPWords : ∀ i<NV,readComplex s.memory source i=p.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
 ∃ ticks final,execute (rawPowerProgram radix) ticks s=some final ∧ final.pc=address radix 8 ∧
   (∀ i<e,readComplex final.memory output i=(p%M).coeff i) ∧
   (∀ x,(x<output ∨ output+2*e≤x) → (x<W ∨ powerArena radix NW NV e B≤x) → final.memory x=s.memory x) ∧
   (∀ r,2360≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) ∧
   ticks≤NLAPolynomialRemainderNodeCalls.divisionClock radix NV (e+1) e+19*e+50 := by
 have hSupport : M.degree < ((e+1 : ℕ) : WithBot ℕ) := by
   rw [Polynomial.degree_eq_natDegree hM.ne_zero,hDegree]
   exact_mod_cast (show e<e+1 by omega)
 have hBound : M.degree≤(e : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree hM.ne_zero,hDegree]
 obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hResultCount,hDest,hWords,hMemory,hIndices,hReals⟩ :=
   NLAPolynomialRemainderNode.nodeProgram_correct radix NV (e+1) source mbase W e output hk
     hPBefore hQBefore hOutBefore p M hM hp hSupport hBound {s with pc := 0} rfl
     hN hUq hP hQ hW hCapacity hOutput hPWords hMWords
 rw [hDegree] at hClock hMemory
 have hEnd : NLAPolynomialRemainderNodeCalls.workspaceEnd radix NV W e≤powerArena radix NW NV e B := by
   rw [hWork]
   exact node_end_le_power_arena radix NW NV e B hCount
 refine ⟨ticks+1,callResult radix 7 8 result,
   execute_call radix 7 8 (NLAPolynomialRemainderNodeProgram.nodeProgram radix) (by decide) rfl s result hpc ticks hRun hHalt,
   rfl,?_,?_,hIndices,hReals,by omega⟩
 · change ∀ i<e,readComplex result.memory output i=(p%M).coeff i
   simpa only [Polynomial.modByMonic_eq_mod _ hM] using hWords
 · intro x hOut hx
   apply hMemory x hOut
   rcases hx with h|h
   · exact Or.inl h
   · exact Or.inr (hEnd.trans h)

theorem power_trace (radix NW NV e source mbase B : ℕ) (hk : 2≤radix) (he : 0<e)
 (hPBefore : source+2*e≤powerArena radix NW NV e B)
 (hQBefore : mbase+2*(e+1)≤powerArena radix NW NV e B)
 (p M : Polynomial ℂ) (hp : p.degree < (e : WithBot ℕ)) (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=address radix 9)
 (hInput : NLABrentKungModularPowerData.Inputs e (e+1) source mbase (powerArena radix NW NV e B) s)
 (hPWords : ∀ i<e,readComplex s.memory source i=p.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
 ∃ ticks final,execute (rawPowerProgram radix) ticks s=some final ∧ final.pc=address radix 10 ∧
   (∀ i<e,readComplex final.memory (powerArena radix NW NV e B) i=(p^(e+1)%M).coeff i) ∧
   (∀ x,(x<powerArena radix NW NV e B ∨ workspaceEnd radix NW NV e B≤x) → final.memory x=s.memory x) ∧
   (∀ r,22052≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) ∧
   ticks≤NLABrentKungModularPowerClock.powerClock radix e (e+1)+1 := by
 have hInitial : NLABrentKungModularPowerData.Inputs e (e+1) source mbase (powerArena radix NW NV e B)
   {s with pc := 0} := ⟨hInput.degree,hInput.exponentValue,hInput.source,hInput.modulus,hInput.arena⟩
 obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hCount,hPointer,hEnd,hWords,hMemory,hIndices,hReals⟩ :=
   NLABrentKungModularPowerExecution.powerProgram_correct radix e (e+1) source mbase (powerArena radix NW NV e B)
     hk he hPBefore hQBefore p M hp hM hDegree {s with pc := 0} rfl hInitial hPWords hMWords
 rw [power_end_eq] at hMemory
 exact ⟨ticks+1,callResult radix 9 10 result,
   execute_call radix 9 10 (NLABrentKungModularPowerProgram.powerProgram radix) (by decide) rfl s result hpc ticks hRun hHalt,
   rfl,hWords,hMemory,hIndices,hReals,by omega⟩

end NLABrentKungRawPowerCalls
