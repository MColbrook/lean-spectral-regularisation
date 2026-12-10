module

public import SpectralRegularisation.Implementation.BrentKungRawPowerCallerWork
public import SpectralRegularisation.Implementation.BrentKungRawPowerRuntimeWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawPowerRateExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree
 NLABrentKungRawPowerProgram NLABrentKungRawPowerGeometry NLABrentKungRawPowerData
 NLABrentKungRawPowerSuffix NLABrentKungRawPowerExecution NLABrentKungRawPowerRuntime

theorem rawPowerProgram_with_rate (a NW NV wbase vbase B : ℕ) (ha : 0<a)
 (W v : Polynomial ℂ) (hW : W≠0) (hWSupport : W.degree < (NW : WithBot ℕ))
 (hVSupport : v.degree < (NV : WithBot ℕ))
 (hWBefore : wbase+2*NW≤B) (hVBefore : vbase+2*NV≤B)
 (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs NW NV wbase vbase B initial)
 (hWWords : ∀ i<NW,readComplex initial.memory wbase i=W.coeff i)
 (hVWords : ∀ i<NV,readComplex initial.memory vbase i=v.coeff i) :
 ∃ ticks final,execute (rawPowerProgram (2^a)) ticks initial=some final ∧
   Halted (rawPowerProgram (2^a)) final ∧ final.pc=address (2^a) 11 ∧
   final.indices 0=W.natDegree ∧ final.indices 16=powerArena (2^a) NW NV W.natDegree B ∧
   final.indices 17=workspaceEnd (2^a) NW NV W.natDegree B ∧
   final.indices 18=B ∧ final.indices 19=W.natDegree+1 ∧
   (normalizedModulus W).Monic ∧ (normalizedModulus W).natDegree=W.natDegree ∧
   (∀ i<W.natDegree+1,readComplex final.memory B i=(normalizedModulus W).coeff i) ∧
   (∀ i<W.natDegree,readComplex final.memory (powerArena (2^a) NW NV W.natDegree B) i=
     (v^(W.natDegree+1)%normalizedModulus W).coeff i) ∧
   (∀ x,(x<B ∨ workspaceEnd (2^a) NW NV W.natDegree B≤x) → final.memory x=initial.memory x) ∧
   (∀ r,23200≤r → final.indices r=initial.indices r) ∧
   (∀ r,32≤r → final.registers r=initial.registers r) ∧
   (ticks:ℝ)≤clockConstant a*((Nat.clog 2 (NW+NV+2):ℝ)+2)^2*
     ((NW+NV+2:ℕ):ℝ)^NLAPolynomialClientRuntime.exponent a  := by
 have hk : 2≤(2:ℕ)^a := by
   have h := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (show 1≤a by omega)
   simpa only [pow_one] using h
 obtain ⟨ticks,final,hRun,hHalt,hPc,hN,hBase,hEnd,hMB,hMq,hMonic,hDegree,hModWords,hWords,hMemory,hIndices,hReals,hClock⟩ :=
   rawPowerProgram_correct (2^a) NW NV wbase vbase B hk W v hW hWSupport hVSupport hWBefore hVBefore
     initial hpc hInput hWWords hVWords
 refine ⟨ticks,final,hRun,hHalt,hPc,hN,hBase,hEnd,hMB,hMq,hMonic,hDegree,hModWords,hWords,hMemory,hIndices,hReals,?_⟩
 have hNat : W.natDegree<NW := by
   rw [Polynomial.degree_eq_natDegree hW] at hWSupport
   exact_mod_cast hWSupport
 have hTicks : (ticks:ℝ)≤(rawClock (2^a) NW NV W.natDegree:ℝ) := by exact_mod_cast hClock
 exact hTicks.trans (rawClock_bound a NW NV W.natDegree ha (by omega))

end NLABrentKungRawPowerRateExecution
