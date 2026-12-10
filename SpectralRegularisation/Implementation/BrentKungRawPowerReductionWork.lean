module

public import SpectralRegularisation.Implementation.BrentKungRawPowerNormalizationWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawPowerReduction
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
 NLABrentKungRawPowerProgram NLABrentKungRawPowerSetup NLABrentKungRawPowerGeometry
 NLABrentKungRawPowerCalls NLABrentKungRawPowerData

/-- The positive-degree branch really computes the unrestricted base modulo
the copied monic modulus, while preserving the original raw inputs. -/
theorem reduction_prefix (radix NW NV wbase vbase e B : ℕ) (hk : 2≤radix)
 (he : 0<e) (hCount : e+1≤NW) (hVBefore : vbase+2*NV≤B)
 (v M : Polynomial ℂ) (hv : v.degree < (NV : WithBot ℕ))
 (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=address radix 5)
 (hCache : Cache radix NW NV wbase vbase e B s) (hZero : s.indices 7=0)
 (hVWords : ∀ i<NV,readComplex s.memory vbase i=v.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory B i=M.coeff i) :
 ∃ ticks ready,execute (rawPowerProgram radix) ticks s=some ready ∧
   ready.pc=address radix 8 ∧ Cache radix NW NV wbase vbase e B ready ∧
   (∀ i<e,readComplex ready.memory (residueBase NW B) i=(v%M).coeff i) ∧
   (∀ x,(x<residueBase NW B ∨ powerArena radix NW NV e B≤x) → ready.memory x=s.memory x) ∧
   (∀ r,23200≤r → ready.indices r=s.indices r) ∧
   (∀ r,32≤r → ready.registers r=s.registers r) ∧
   ticks≤NLAPolynomialRemainderNodeCalls.divisionClock radix NV (e+1) e+19*e+60 := by
 let guarded := guardState radix s
 have hGuard : execute (rawPowerProgram radix) 1 s=some guarded := guard_execute radix s hpc
 have hGuardPc : guarded.pc=address radix 6 := by
   simp only [guarded,guardState,hZero,hCache.degreeValue,ite_eq_left he]
 have hGuardCache : Cache radix NW NV wbase vbase e B guarded :=
   cache_of_frame _ _ _ _ _ _ _ s guarded hCache (fun _ _ _ => rfl)
 let args := prepared radix 6 7 remainderAssignments guarded
 have hArgsTrace : execute (rawPowerProgram radix) (remainderAssignments.length+1) guarded=some args :=
   setup_execution radix 6 7 remainderAssignments (by decide) rfl guarded hGuardPc
 have hArgsMemory : args.memory=s.memory := prepared_memory _ _ _ _ _
 have hArgsCache : Cache radix NW NV wbase vbase e B args := by
   apply prepared_cache _ _ _ _ _ _ _ _ _ _ guarded hGuardCache
   intro r hlo hhi
   simp [remainderAssignments,destination]
   omega
 obtain ⟨hN,hUq,hP,hQ,hW,hCapacity,hOut⟩ := remainder_values {guarded with pc := 0}
 have hPBefore : vbase+2*NV≤nodeArena NW e B := by
   dsimp [nodeArena,residueBase]
   omega
 have hQBefore : B+2*(e+1)≤nodeArena NW e B := by
   have hMul := Nat.mul_le_mul_left 2 hCount
   dsimp [nodeArena,residueBase]
   omega
 obtain ⟨ticks,ready,hRun,hReadyPc,hWords,hMemory,hIndices,hReals,hClock⟩ :=
   remainder_trace radix NW NV e vbase B (residueBase NW B) (nodeArena NW e B) B hk hCount
     hPBefore hQBefore le_rfl rfl v M hv hM hDegree args rfl
     (hN.trans hCache.baseCount) (hUq.trans hCache.trueCount)
     (hP.trans hCache.baseSource) (hQ.trans hCache.arena)
     (hW.trans hCache.nodeBase) (hCapacity.trans hCache.degreeValue)
     (hOut.trans hCache.copiedEnd)
     (by simpa only [hArgsMemory] using hVWords) (by simpa only [hArgsMemory] using hMWords)
 refine ⟨1+(remainderAssignments.length+1)+ticks,ready,?_,hReadyPc,?_,hWords,?_,?_,?_,?_⟩
 · rw [execute_add,execute_add,hGuard,Option.bind_some,hArgsTrace,Option.bind_some,hRun]
 · exact cache_of_frame _ _ _ _ _ _ _ args ready hArgsCache (fun r hlo _ => hIndices r (by omega))
 · intro x hx
   rw [hMemory x ?_ ?_,hArgsMemory]
   · rcases hx with h|h
     · exact Or.inl h
     · exact Or.inr (by dsimp [powerArena,nodeArena] at h;omega)
   · rcases hx with h|h
     · exact Or.inl (by dsimp [nodeArena];omega)
     · exact Or.inr h
 · intro r hr
   exact (hIndices r (by omega)).trans
     (prepared_index _ _ _ _ _ _ (by simp [remainderAssignments,destination];omega))
 · intro r hr
   exact (hReals r hr).trans (congrFun (prepared_registers radix 6 7 remainderAssignments guarded) r)
 · simp only [remainderAssignments,List.length_cons,List.length_nil]
   omega

end NLABrentKungRawPowerReduction
