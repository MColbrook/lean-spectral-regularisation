module

public import SpectralRegularisation.Implementation.BrentKungRawPowerSuffixWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawPowerExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree
 NLABrentKungRawPowerProgram NLABrentKungRawPowerGeometry NLABrentKungRawPowerData
 NLABrentKungRawPowerNormalization NLABrentKungRawPowerSuffix

/-- Raw nonzero modulus and arbitrary base arrays suffice: degree, monic
normalization, reduction and the original-degree saturation exponent are all
computed by the one fixed program. No inverse or GCD is claimed here. -/
theorem rawPowerProgram_correct (radix NW NV wbase vbase B : ℕ) (hk : 2≤radix)
 (W v : Polynomial ℂ) (hW : W≠0) (hWSupport : W.degree < (NW : WithBot ℕ))
 (hVSupport : v.degree < (NV : WithBot ℕ))
 (hWBefore : wbase+2*NW≤B) (hVBefore : vbase+2*NV≤B)
 (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs NW NV wbase vbase B initial)
 (hWWords : ∀ i<NW,readComplex initial.memory wbase i=W.coeff i)
 (hVWords : ∀ i<NV,readComplex initial.memory vbase i=v.coeff i) :
 ∃ ticks final,execute (rawPowerProgram radix) ticks initial=some final ∧
   Halted (rawPowerProgram radix) final ∧ final.pc=address radix 11 ∧
   final.indices 0=W.natDegree ∧ final.indices 16=powerArena radix NW NV W.natDegree B ∧
   final.indices 17=workspaceEnd radix NW NV W.natDegree B ∧
   final.indices 18=B ∧ final.indices 19=W.natDegree+1 ∧
   (normalizedModulus W).Monic ∧ (normalizedModulus W).natDegree=W.natDegree ∧
   (∀ i<W.natDegree+1,readComplex final.memory B i=(normalizedModulus W).coeff i) ∧
   (∀ i<W.natDegree,readComplex final.memory (powerArena radix NW NV W.natDegree B) i=
     (v^(W.natDegree+1)%normalizedModulus W).coeff i) ∧
   (∀ x,(x<B ∨ workspaceEnd radix NW NV W.natDegree B≤x) → final.memory x=initial.memory x) ∧
   (∀ r,23200≤r → final.indices r=initial.indices r) ∧
   (∀ r,32≤r → final.registers r=initial.registers r) ∧
   ticks≤42*NW+55+suffixClock radix NV W.natDegree := by
 obtain ⟨tn,ready,hNorm,hNormPc,hCache,hZero,hCount,hModulusWords,hBaseWords,hNormMemory,hNormIndices,hNormReals,hNormClock⟩ :=
   normalization_prefix radix NW NV wbase vbase B W v hW hWSupport hWBefore hVBefore
     initial hpc hInput hWWords hVWords
 have hM := normalizedModulus_monic W hW
 have hDegree := normalizedModulus_natDegree W hW
 obtain ⟨ts,final,hSuffix,hHalt,hPc,hN,hBase,hEnd,hMB,hMq,hWords,hSuffixMemory,hSuffixIndices,hSuffixReals,hSuffixClock⟩ :=
   suffix_execution radix NW NV wbase vbase W.natDegree B hk hCount hVBefore v (normalizedModulus W)
     hVSupport hM hDegree ready hNormPc hCache hZero hBaseWords hModulusWords
 refine ⟨tn+ts,final,?_,hHalt,hPc,hN,hBase,hEnd,hMB,hMq,hM,hDegree,?_,hWords,?_,?_,?_,by omega⟩
 · rw [execute_add,hNorm,Option.bind_some,hSuffix]
 · intro i hi
   have hMul := Nat.mul_le_mul_left 2 hCount
   rw [NLAPolynomialPadCopy.readComplex_congr B i
     (hSuffixMemory _ (Or.inl (by dsimp [residueBase];omega)))
     (hSuffixMemory _ (Or.inl (by dsimp [residueBase];omega)))]
   exact hModulusWords i hi
 · intro x hx
   have hBefore : B≤residueBase NW B := by dsimp [residueBase];omega
   have hAfter : residueBase NW B≤workspaceEnd radix NW NV W.natDegree B := by
     dsimp [workspaceEnd,powerArena,nodeArena]
     omega
   have hSuffixOut : x<residueBase NW B ∨ workspaceEnd radix NW NV W.natDegree B≤x := by
     rcases hx with h|h
     · exact Or.inl (by omega)
     · exact Or.inr h
   have hNormOut : x<B ∨ residueBase NW B≤x := by
     rcases hx with h|h
     · exact Or.inl h
     · exact Or.inr (by omega)
   rw [hSuffixMemory x hSuffixOut,hNormMemory x hNormOut]
 · intro r hr
   exact (hSuffixIndices r hr).trans (hNormIndices r hr)
 · intro r hr
   exact (hSuffixReals r hr).trans (hNormReals r hr)

end NLABrentKungRawPowerExecution
