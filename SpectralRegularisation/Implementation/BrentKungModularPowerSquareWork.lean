module

public import SpectralRegularisation.Implementation.BrentKungModularPowerCacheWork
public import SpectralRegularisation.Implementation.BrentKungModularPowerCopyWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularPowerSquare
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
 NLABrentKungModularPowerProgram NLABrentKungModularPowerSetup NLABrentKungModularPowerCalls
 NLABrentKungModularPowerData NLABrentKungModularPowerCache NLABrentKungModularPowerCopy
 NLABrentKungModularPowerAlgebra

/-- Executes the square/remainder, copies its ordinary coefficients into the
base buffer, and advances the remaining exponent to the computed quotient. -/
theorem square_trace (radix e exponent pbase mbase B n : ℕ)
 (hk : 2≤radix) (he : 0<e) (hModulus : mbase+2*(e+1)≤B)
 (M acc basePoly : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
 (hAccDegree : acc.degree < (e : WithBot ℕ)) (hBaseDegree : basePoly.degree < (e : WithBot ℕ))
 (s : MachineState) (hpc : s.pc=address radix 14)
 (hCache : Cache radix e exponent pbase mbase B n s) (hHalf : s.indices 22019=n/2)
 (hAcc : ∀ i<e,readComplex s.memory B i=acc.coeff i)
 (hBase : ∀ i<e,readComplex s.memory (B+2*e) i=basePoly.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
 ∃ ticks final,execute (powerProgram radix) ticks s=some final ∧
   final.pc=address radix 6 ∧
   Invariant radix e exponent pbase mbase B (n/2) M acc ((basePoly*basePoly)%M) s final ∧
   ticks≤NLABrentKungModularProductProgram.productClock radix e+12*e+24 := by
 let args := prepared radix 14 15 squareAssignments s
 have hArgsTrace : execute (powerProgram radix) (squareAssignments.length+1) s=some args :=
   setup_execution radix 14 15 squareAssignments (by decide) rfl s hpc
 have hArgsMemory : args.memory=s.memory := prepared_memory _ _ _ _ _
 have hArgsCache : Cache radix e exponent pbase mbase B n args := by
   apply prepared_cache _ _ _ _ _ _ _ _ _ _ s hCache
   intro r hlo hhi
   simp [squareAssignments,destination]
   omega
 obtain ⟨hvE,hvLeft,hvRight,hvM,hvOut,hvWork⟩ := square_values {s with pc := 0}
 obtain ⟨tm,product,hProductTrace,hProductPc,hProductWords,hProductMemory,hProductIndices,
     hProductReals,hProductClock⟩ :=
   product_trace radix 15 16 e (B+2*e) (B+2*e) mbase (B+4*e) (workBase e B)
     (by decide) rfl hk he (by dsimp [workBase];omega) (by dsimp [workBase];omega)
     (by dsimp [workBase];omega) (by dsimp [workBase];omega)
     basePoly basePoly M hM hDegree hBaseDegree hBaseDegree args rfl
     (hvE.trans hCache.degree) (hvLeft.trans hCache.base) (hvRight.trans hCache.base)
     (hvM.trans hCache.modulus) (hvOut.trans hCache.temporary) (hvWork.trans hCache.work)
     (by simpa only [hArgsMemory] using hBase) (by simpa only [hArgsMemory] using hBase)
     (by simpa only [hArgsMemory] using hMWords)
 have hProductCache : Cache radix e exponent pbase mbase B n product :=
   cache_of_frame _ _ _ _ _ _ _ args product hArgsCache
     (fun r hlo _ => hProductIndices r (by omega))
 let copyArgs := prepared radix 16 17 baseAssignments product
 have hCopyArgsTrace : execute (powerProgram radix) (baseAssignments.length+1) product=some copyArgs :=
   setup_execution radix 16 17 baseAssignments (by decide) rfl product hProductPc
 have hCopyArgsMemory : copyArgs.memory=product.memory := prepared_memory _ _ _ _ _
 have hCopyArgsCache : Cache radix e exponent pbase mbase B n copyArgs := by
   apply prepared_cache _ _ _ _ _ _ _ _ _ _ product hProductCache
   intro r hlo hhi
   simp [baseAssignments,destination]
   omega
 obtain ⟨hvCount,hvSource,hvOutput⟩ := base_values {product with pc := 0}
 obtain ⟨tc,copied,hCopyTrace,hCopyPc,hCopyWords,hCopyMemory,hCopyIndices,hCopyReals,hCopyClock⟩ :=
   copy_coefficients radix 17 18 e (B+4*e) (B+2*e) (by decide) rfl (Or.inl (by omega))
     ((basePoly*basePoly)%M) copyArgs rfl (hvCount.trans hProductCache.words)
     (hvSource.trans hProductCache.temporary) (hvOutput.trans hProductCache.base)
     (by simpa only [hCopyArgsMemory] using hProductWords)
 have hCopiedCache : Cache radix e exponent pbase mbase B n copied :=
   cache_of_frame _ _ _ _ _ _ _ copyArgs copied hCopyArgsCache
     (fun r hlo _ => hCopyIndices r (by omega))
 have hCopiedHalf : copied.indices 22019=n/2 := by
   rw [hCopyIndices 22019 (by decide)]
   change (prepared radix 16 17 baseAssignments product).indices 22019=n/2
   rw [prepared_index _ _ _ _ _ _ (by simp [baseAssignments,destination])]
   rw [hProductIndices 22019 (by decide)]
   change (prepared radix 14 15 squareAssignments s).indices 22019=n/2
   rw [prepared_index _ _ _ _ _ _ (by simp [squareAssignments,destination])]
   exact hHalf
 let final := prepared radix 18 6 advanceAssignments copied
 have hAdvanceTrace : execute (powerProgram radix) (advanceAssignments.length+1) copied=some final :=
   setup_execution radix 18 6 advanceAssignments (by decide) rfl copied hCopyPc
 have hFinalCache := advance_cache radix e exponent pbase mbase B n (n/2) copied hCopiedCache hCopiedHalf
 have hFinalMemory : final.memory=copied.memory := prepared_memory _ _ _ _ _
 have hFrame (x : ℕ) (hx : x<B ∨ workspaceEnd radix e B≤x) : final.memory x=s.memory x := by
   have hEnd := work_le_end radix e B
   have hOutsideCopy : x<B+2*e ∨ B+2*e+2*e≤x := by dsimp [workBase] at hEnd;omega
   obtain ⟨hOutsideTemp,hOutsideWork⟩ := outside_arena radix e B x hx
   rw [hFinalMemory,hCopyMemory x hOutsideCopy,hCopyArgsMemory,
     hProductMemory x hOutsideTemp hOutsideWork,hArgsMemory]
 have hAccumulatorWords (i : ℕ) (hi : i<e) : readComplex final.memory B i=acc.coeff i := by
   have hWord (x : ℕ) (hx : x<B+2*e) : final.memory x=s.memory x := by
     rw [hFinalMemory,hCopyMemory x (Or.inl hx),hCopyArgsMemory,
       hProductMemory x (Or.inl (by omega)) (Or.inl (by dsimp [workBase];omega)),hArgsMemory]
   rw [NLAPolynomialPadCopy.readComplex_congr B i (hWord _ (by omega)) (hWord _ (by omega))]
   exact hAcc i hi
 have hTrace : execute (powerProgram radix)
   ((squareAssignments.length+1)+tm+(baseAssignments.length+1)+tc+(advanceAssignments.length+1))
   s=some final := by
   rw [execute_add,execute_add,execute_add,execute_add,hArgsTrace,Option.bind_some,hProductTrace,
     Option.bind_some,hCopyArgsTrace,Option.bind_some,hCopyTrace,Option.bind_some,hAdvanceTrace]
 refine ⟨_,final,hTrace,rfl,?_,?_⟩
 · refine ⟨hFinalCache,?_,hAccDegree,squareResidue_degree e M basePoly hM hDegree,
     hAccumulatorWords,?_,?_,hFrame,?_,?_⟩
   · change (run advanceAssignments {copied with pc := 0}).indices 7=0
     simp [advanceAssignments,run,applyAssignment,value,destination]
   · simpa only [hFinalMemory] using hCopyWords
   · intro i hi
     obtain ⟨hRe,hIm⟩ := original_word_below_arena (e+1) mbase B i hModulus hi
     rw [NLAPolynomialPadCopy.readComplex_congr mbase i
       (hFrame _ (Or.inl hRe)) (hFrame _ (Or.inl hIm))]
     exact hMWords i hi
   · intro r hr
     exact (prepared_index _ _ _ _ _ _ (by simp [advanceAssignments,destination];omega)).trans
       ((hCopyIndices r (by omega)).trans
         ((prepared_index _ _ _ _ _ _ (by simp [baseAssignments,destination];omega)).trans
           ((hProductIndices r (by omega)).trans
             (prepared_index _ _ _ _ _ _ (by simp [squareAssignments,destination];omega)))))
   · intro r hr
     exact (congrFun (prepared_registers radix 18 6 advanceAssignments copied) r).trans
       ((hCopyReals r (by omega)).trans
         ((congrFun (prepared_registers radix 16 17 baseAssignments product) r).trans
           ((hProductReals r hr).trans (congrFun (prepared_registers radix 14 15 squareAssignments s) r))))
 · simp only [squareAssignments,baseAssignments,advanceAssignments,List.length_cons,List.length_nil]
   omega

end NLABrentKungModularPowerSquare
