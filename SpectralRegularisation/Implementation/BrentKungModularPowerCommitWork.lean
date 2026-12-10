module

public import SpectralRegularisation.Implementation.BrentKungModularPowerCacheWork
public import SpectralRegularisation.Implementation.BrentKungModularPowerCopyWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularPowerCommit
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
 NLABrentKungModularPowerProgram NLABrentKungModularPowerSetup NLABrentKungModularPowerData
 NLABrentKungModularPowerCache NLABrentKungModularPowerCopy NLABrentKungModularPowerAlgebra

/-- The computed low bit controls a real branch. The odd branch copies the
already computed candidate; the even branch executes no accumulator write. -/
theorem commit_trace (radix e exponent pbase mbase B n : ℕ)
 (hModulus : mbase+2*(e+1)≤B) (M acc basePoly : Polynomial ℂ)
 (s : MachineState) (hpc : s.pc=address radix 11)
 (hCache : Cache radix e exponent pbase mbase B n s) (hBit : s.indices 22020=n%2)
 (hAcc : ∀ i<e,readComplex s.memory B i=acc.coeff i)
 (hBase : ∀ i<e,readComplex s.memory (B+2*e) i=basePoly.coeff i)
 (hModulusWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i)
 (hCandidate : ∀ i<e,readComplex s.memory (B+4*e) i=((acc*basePoly)%M).coeff i) :
 ∃ ticks final,execute (powerProgram radix) ticks s=some final ∧ final.pc=address radix 14 ∧
   Cache radix e exponent pbase mbase B n final ∧
   (∀ i<e,readComplex final.memory B i=(binaryAccumulator M acc basePoly (n%2)).coeff i) ∧
   (∀ i<e,readComplex final.memory (B+2*e) i=basePoly.coeff i) ∧
   (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
   (∀ x,(x<B ∨ B+2*e≤x) → final.memory x=s.memory x) ∧
   (∀ r,22000≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) ∧ ticks≤12*e+13 := by
 let guarded := branchState radix 22020 22010 14 12 s
 have hGuardTrace : execute (powerProgram radix) 1 s=some guarded :=
   branch_execute radix 11 22020 22010 14 12 (by decide) rfl s hpc
 have hGuardCache : Cache radix e exponent pbase mbase B n guarded :=
   cache_of_frame _ _ _ _ _ _ _ s guarded hCache (fun _ _ _ => rfl)
 by_cases hEven : n%2=0
 · have hGuardPc : guarded.pc=address radix 14 := by
     simp only [guarded,branchState,hBit,hCache.one,hEven,show (0:ℕ)<1 by decide,ite_true]
   refine ⟨1,guarded,hGuardTrace,hGuardPc,hGuardCache,?_,hBase,hModulusWords,
     fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,by omega⟩
   intro i hi
   change readComplex s.memory B i=(binaryAccumulator M acc basePoly (n%2)).coeff i
   simpa only [binaryAccumulator,hEven,ite_true] using hAcc i hi
 · have hGuardPc : guarded.pc=address radix 12 := by
     have hNot : ¬n%2<1 := by omega
     simp only [guarded,branchState,hBit,hCache.one,hNot,ite_false]
   let args := prepared radix 12 13 accumulatorAssignments guarded
   have hArgsTrace : execute (powerProgram radix) (accumulatorAssignments.length+1) guarded=some args :=
     setup_execution radix 12 13 accumulatorAssignments (by decide) rfl guarded hGuardPc
   have hArgsMemory : args.memory=s.memory := prepared_memory _ _ _ _ _
   obtain ⟨hvCount,hvSource,hvOutput⟩ := accumulator_values {guarded with pc := 0}
   obtain ⟨tc,result,hCopyTrace,hCopyPc,hCopyWords,hCopyMemory,hCopyIndices,hCopyReals,hCopyClock⟩ :=
     copy_coefficients radix 13 14 e (B+4*e) B (by decide) rfl (Or.inl (by omega))
       ((acc*basePoly)%M) args rfl (hvCount.trans hCache.words)
       (hvSource.trans hCache.temporary) (hvOutput.trans hCache.accumulator)
       (by simpa only [hArgsMemory] using hCandidate)
   have hIndices (r : ℕ) (hr : 22000≤r) : result.indices r=s.indices r :=
     (hCopyIndices r (by omega)).trans
       (prepared_index _ _ _ _ _ _ (by simp [accumulatorAssignments,destination];omega))
   have hMemory (x : ℕ) (hx : x<B ∨ B+2*e≤x) : result.memory x=s.memory x := by
     rw [hCopyMemory x hx,hArgsMemory]
   have hTrace : execute (powerProgram radix) (1+(accumulatorAssignments.length+1)+tc) s=some result := by
     rw [execute_add,execute_add,hGuardTrace,Option.bind_some,hArgsTrace,Option.bind_some,hCopyTrace]
   refine ⟨_,result,hTrace,hCopyPc,cache_of_frame _ _ _ _ _ _ _ s result hCache
     (fun r hlo _ => hIndices r hlo),?_,?_,?_,hMemory,hIndices,?_,?_⟩
   · simpa only [binaryAccumulator,ite_eq_right hEven] using hCopyWords
   · intro i hi
     rw [NLAPolynomialPadCopy.readComplex_congr (B+2*e) i
       (hMemory _ (Or.inr (by omega))) (hMemory _ (Or.inr (by omega)))]
     exact hBase i hi
   · intro i hi
     obtain ⟨hRe,hIm⟩ := original_word_below_arena (e+1) mbase B i hModulus hi
     rw [NLAPolynomialPadCopy.readComplex_congr mbase i
       (hMemory _ (Or.inl hRe)) (hMemory _ (Or.inl hIm))]
     exact hModulusWords i hi
   · intro r hr
     exact (hCopyReals r (by omega)).trans (congrFun (prepared_registers radix 12 13 accumulatorAssignments guarded) r)
   · simp only [accumulatorAssignments,List.length_cons,List.length_nil]
     omega

end NLABrentKungModularPowerCommit
