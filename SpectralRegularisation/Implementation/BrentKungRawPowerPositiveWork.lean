module

public import SpectralRegularisation.Implementation.BrentKungRawPowerReductionWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawPowerPositive
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
 NLABrentKungRawPowerProgram NLABrentKungRawPowerSetup NLABrentKungRawPowerGeometry
 NLABrentKungRawPowerCalls NLABrentKungRawPowerData

/-- The already reduced ordinary array is passed to the actual power code;
the returned polynomial is the power of the original unrestricted base. -/
theorem powering_prefix (radix NW NV wbase vbase e B : ℕ) (hk : 2≤radix)
 (he : 0<e) (hCount : e+1≤NW) (v M : Polynomial ℂ)
 (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=address radix 8)
 (hCache : Cache radix NW NV wbase vbase e B s)
 (hVWords : ∀ i<e,readComplex s.memory (residueBase NW B) i=(v%M).coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory B i=M.coeff i) :
 ∃ ticks ready,execute (rawPowerProgram radix) ticks s=some ready ∧
   ready.pc=address radix 10 ∧ Cache radix NW NV wbase vbase e B ready ∧
   (∀ i<e,readComplex ready.memory (powerArena radix NW NV e B) i=(v^(e+1)%M).coeff i) ∧
   (∀ x,(x<powerArena radix NW NV e B ∨ workspaceEnd radix NW NV e B≤x) → ready.memory x=s.memory x) ∧
   (∀ r,23200≤r → ready.indices r=s.indices r) ∧
   (∀ r,32≤r → ready.registers r=s.registers r) ∧
   ticks≤NLABrentKungModularPowerClock.powerClock radix e (e+1)+8 := by
 let args := prepared radix 8 9 powerAssignments s
 have hArgsTrace : execute (rawPowerProgram radix) (powerAssignments.length+1) s=some args :=
   setup_execution radix 8 9 powerAssignments (by decide) rfl s hpc
 have hArgsMemory : args.memory=s.memory := prepared_memory _ _ _ _ _
 have hArgsCache : Cache radix NW NV wbase vbase e B args := by
   apply prepared_cache _ _ _ _ _ _ _ _ _ _ s hCache
   intro r hlo hhi
   simp [powerAssignments,destination]
   omega
 obtain ⟨hDegreeArg,hExponent,hSource,hModulus,hArena⟩ := power_values {s with pc := 0}
 have hInput : NLABrentKungModularPowerData.Inputs e (e+1) (residueBase NW B) B
   (powerArena radix NW NV e B) args :=
   ⟨hDegreeArg.trans hCache.degreeValue,hExponent.trans hCache.trueCount,
     hSource.trans hCache.copiedEnd,hModulus.trans hCache.arena,hArena.trans hCache.powerBase⟩
 have hSupport : (v%M).degree < (e : WithBot ℕ) := by
   simpa only [Polynomial.degree_eq_natDegree hM.ne_zero,hDegree] using Polynomial.degree_mod_lt v hM.ne_zero
 have hPBefore : residueBase NW B+2*e≤powerArena radix NW NV e B := by
   dsimp [powerArena,nodeArena]
   omega
 have hQBefore : B+2*(e+1)≤powerArena radix NW NV e B := by
   have hMul := Nat.mul_le_mul_left 2 hCount
   dsimp [powerArena,nodeArena,residueBase]
   omega
 obtain ⟨ticks,ready,hRun,hReadyPc,hWords,hMemory,hIndices,hReals,hClock⟩ :=
   power_trace radix NW NV e (residueBase NW B) B B hk he hPBefore hQBefore (v%M) M
     hSupport hM hDegree args rfl hInput
     (by simpa only [hArgsMemory] using hVWords) (by simpa only [hArgsMemory] using hMWords)
 refine ⟨powerAssignments.length+1+ticks,ready,?_,hReadyPc,?_,?_,?_,?_,?_,?_⟩
 · rw [execute_add,hArgsTrace,Option.bind_some,hRun]
 · exact cache_of_frame _ _ _ _ _ _ _ args ready hArgsCache (fun r hlo _ => hIndices r (by omega))
 · intro i hi
   rw [hWords i hi,NLABrentKungModularPowerAlgebra.reduced_power]
 · intro x hx
   rw [hMemory x hx,hArgsMemory]
 · intro r hr
   exact (hIndices r (by omega)).trans
     (prepared_index _ _ _ _ _ _ (by simp [powerAssignments,destination];omega))
 · intro r hr
   exact (hReals r hr).trans (congrFun (prepared_registers radix 8 9 powerAssignments s) r)
 · simp only [powerAssignments,List.length_cons,List.length_nil]
   omega

end NLABrentKungRawPowerPositive
