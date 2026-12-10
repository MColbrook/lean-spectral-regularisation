module

public import SpectralRegularisation.Implementation.BrentKungRawPowerFinishWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawPowerSuffix
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
 NLABrentKungRawPowerProgram NLABrentKungRawPowerSetup NLABrentKungRawPowerGeometry
 NLABrentKungRawPowerData NLABrentKungRawPowerReduction NLABrentKungRawPowerPositive
 NLABrentKungRawPowerFinish

theorem positive_suffix (radix NW NV wbase vbase e B : ℕ) (hk : 2≤radix)
 (he : 0<e) (hCount : e+1≤NW) (hVBefore : vbase+2*NV≤B)
 (v M : Polynomial ℂ) (hv : v.degree < (NV : WithBot ℕ))
 (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=address radix 5)
 (hCache : Cache radix NW NV wbase vbase e B s) (hZero : s.indices 7=0)
 (hVWords : ∀ i<NV,readComplex s.memory vbase i=v.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory B i=M.coeff i) :
 ∃ ticks final,execute (rawPowerProgram radix) ticks s=some final ∧
   Halted (rawPowerProgram radix) final ∧ final.pc=address radix 11 ∧
   final.indices 0=e ∧ final.indices 16=powerArena radix NW NV e B ∧
   final.indices 17=workspaceEnd radix NW NV e B ∧ final.indices 18=B ∧ final.indices 19=e+1 ∧
   (∀ i<e,readComplex final.memory (powerArena radix NW NV e B) i=(v^(e+1)%M).coeff i) ∧
   (∀ x,(x<residueBase NW B ∨ workspaceEnd radix NW NV e B≤x) → final.memory x=s.memory x) ∧
   (∀ r,23200≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) ∧
   ticks≤NLAPolynomialRemainderNodeCalls.divisionClock radix NV (e+1) e+19*e+
     NLABrentKungModularPowerClock.powerClock radix e (e+1)+75 := by
 obtain ⟨tr,reduced,hReduction,hRedPc,hRedCache,hRedWords,hRedMemory,hRedIndices,hRedReals,hRedClock⟩ :=
   reduction_prefix radix NW NV wbase vbase e B hk he hCount hVBefore v M hv hM hDegree s hpc hCache hZero hVWords hMWords
 have hModulusWords (i : ℕ) (hi : i<e+1) : readComplex reduced.memory B i=M.coeff i := by
   have hMul := Nat.mul_le_mul_left 2 hCount
   rw [NLAPolynomialPadCopy.readComplex_congr B i
     (hRedMemory _ (Or.inl (by dsimp [residueBase];omega)))
     (hRedMemory _ (Or.inl (by dsimp [residueBase];omega)))]
   exact hMWords i hi
 obtain ⟨tp,powered,hPower,hPowerPc,hPowerCache,hPowerWords,hPowerMemory,hPowerIndices,hPowerReals,hPowerClock⟩ :=
   powering_prefix radix NW NV wbase vbase e B hk he hCount v M hM hDegree reduced hRedPc hRedCache hRedWords hModulusWords
 obtain ⟨final,hReturn,hHalt,hPc,hOutCount,hOutBase,hOutEnd,hOutM,hOutMq,hReturnMemory,hReturnReals,hReturnIndices⟩ :=
   return_execution radix NW NV wbase vbase e B powered hPowerPc hPowerCache
 refine ⟨tr+tp+7,final,?_,hHalt,hPc,hOutCount,hOutBase,hOutEnd,hOutM,hOutMq,?_,?_,?_,?_,by omega⟩
 · rw [execute_add,execute_add,hReduction,Option.bind_some,hPower,Option.bind_some,hReturn]
 · simpa only [hReturnMemory] using hPowerWords
 · intro x hx
   have hRedOut : x<residueBase NW B ∨ powerArena radix NW NV e B≤x := by
     rcases hx with h|h
     · exact Or.inl h
     · exact Or.inr (by dsimp [workspaceEnd] at h;omega)
   have hPowerOut : x<powerArena radix NW NV e B ∨ workspaceEnd radix NW NV e B≤x := by
     rcases hx with h|h
     · exact Or.inl (by dsimp [powerArena,nodeArena];omega)
     · exact Or.inr h
   rw [hReturnMemory,hPowerMemory x hPowerOut,hRedMemory x hRedOut]
 · intro r hr
   exact (hReturnIndices r hr).trans ((hPowerIndices r hr).trans (hRedIndices r hr))
 · intro r hr
   exact (congrFun hReturnReals r).trans ((hPowerReals r hr).trans (hRedReals r hr))

theorem constant_suffix (radix NW NV wbase vbase B : ℕ)
 (s : MachineState) (hpc : s.pc=address radix 5)
 (hCache : Cache radix NW NV wbase vbase 0 B s) (hZero : s.indices 7=0) :
 ∃ final,execute (rawPowerProgram radix) 8 s=some final ∧
   Halted (rawPowerProgram radix) final ∧ final.pc=address radix 11 ∧
   final.indices 0=0 ∧ final.indices 16=powerArena radix NW NV 0 B ∧
   final.indices 17=workspaceEnd radix NW NV 0 B ∧ final.indices 18=B ∧ final.indices 19=1 ∧
   final.memory=s.memory ∧ final.registers=s.registers ∧
   (∀ r,23200≤r → final.indices r=s.indices r) := by
 let guarded := guardState radix s
 have hGuard := guard_execute radix s hpc
 have hGuardPc : guarded.pc=address radix 10 := by simp only [guarded,guardState,hZero,hCache.degreeValue,lt_self_iff_false,ite_false]
 have hGuardCache : Cache radix NW NV wbase vbase 0 B guarded :=
   cache_of_frame _ _ _ _ _ _ _ s guarded hCache (fun _ _ _ => rfl)
 obtain ⟨final,hReturn,hHalt,hPc,hCount,hBase,hEnd,hM,hMq,hMemory,hReals,hIndices⟩ :=
   return_execution radix NW NV wbase vbase 0 B guarded hGuardPc hGuardCache
 refine ⟨final,?_,hHalt,hPc,hCount,hBase,hEnd,hM,hMq,hMemory,hReals,hIndices⟩
 change execute (rawPowerProgram radix) (1+7) s=some final
 rw [execute_add,hGuard,Option.bind_some,hReturn]

def suffixClock (radix NV e : ℕ) : ℕ :=
 if e=0 then 8 else NLAPolynomialRemainderNodeCalls.divisionClock radix NV (e+1) e+19*e+
   NLABrentKungModularPowerClock.powerClock radix e (e+1)+75

theorem suffix_execution (radix NW NV wbase vbase e B : ℕ) (hk : 2≤radix)
 (hCount : e+1≤NW) (hVBefore : vbase+2*NV≤B)
 (v M : Polynomial ℂ) (hv : v.degree < (NV : WithBot ℕ))
 (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=address radix 5)
 (hCache : Cache radix NW NV wbase vbase e B s) (hZero : s.indices 7=0)
 (hVWords : ∀ i<NV,readComplex s.memory vbase i=v.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory B i=M.coeff i) :
 ∃ ticks final,execute (rawPowerProgram radix) ticks s=some final ∧
   Halted (rawPowerProgram radix) final ∧ final.pc=address radix 11 ∧
   final.indices 0=e ∧ final.indices 16=powerArena radix NW NV e B ∧
   final.indices 17=workspaceEnd radix NW NV e B ∧ final.indices 18=B ∧ final.indices 19=e+1 ∧
   (∀ i<e,readComplex final.memory (powerArena radix NW NV e B) i=(v^(e+1)%M).coeff i) ∧
   (∀ x,(x<residueBase NW B ∨ workspaceEnd radix NW NV e B≤x) → final.memory x=s.memory x) ∧
   (∀ r,23200≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) ∧ ticks≤suffixClock radix NV e := by
 by_cases he : e=0
 · rw [he] at hCache ⊢
   obtain ⟨final,hRun,hHalt,hPc,hN,hBase,hEnd,hM,hMq,hMemory,hReals,hIndices⟩ :=
     constant_suffix radix NW NV wbase vbase B s hpc hCache hZero
   exact ⟨8,final,hRun,hHalt,hPc,hN,hBase,hEnd,hM,hMq,
     (fun i hi => by omega),(fun x _ => congrFun hMemory x),hIndices,
     (fun r _ => congrFun hReals r),by simp [suffixClock]⟩
 · simpa only [suffixClock,ite_eq_right he] using
     positive_suffix radix NW NV wbase vbase e B hk (Nat.pos_of_ne_zero he) hCount hVBefore
       v M hv hM hDegree s hpc hCache hZero hVWords hMWords

end NLABrentKungRawPowerSuffix
