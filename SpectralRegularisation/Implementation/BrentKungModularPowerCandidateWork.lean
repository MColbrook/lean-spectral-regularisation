module

public import SpectralRegularisation.Implementation.BrentKungModularPowerCacheWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularPowerCandidate
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
 NLABrentKungModularPowerProgram NLABrentKungModularPowerSetup
 NLABrentKungModularPowerCalls NLABrentKungModularPowerData NLABrentKungModularPowerCache

/-- The quotient/bit are actually computed, then the candidate accumulator is
actually multiplied and reduced. The two persistent coefficient buffers survive. -/
theorem candidate_trace (radix e exponent pbase mbase B n : ℕ)
 (hk : 2≤radix) (he : 0<e) (hn : 0<n) (hModulus : mbase+2*(e+1)≤B)
 (M acc basePoly : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
 (original s : MachineState) (hpc : s.pc=address radix 6)
 (hInv : Invariant radix e exponent pbase mbase B n M acc basePoly original s) :
 ∃ ticks final,execute (powerProgram radix) ticks s=some final ∧
   final.pc=address radix 11 ∧ Cache radix e exponent pbase mbase B n final ∧
   final.indices 22019=n/2 ∧ final.indices 22020=n%2 ∧
   (∀ i<e,readComplex final.memory (B+4*e) i=((acc*basePoly)%M).coeff i) ∧
   (∀ i<e,readComplex final.memory B i=acc.coeff i) ∧
   (∀ i<e,readComplex final.memory (B+2*e) i=basePoly.coeff i) ∧
   (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
   (∀ x,(x<B+4*e ∨ B+4*e+2*e≤x) →
     (x<workBase e B ∨ workspaceEnd radix e B≤x) → final.memory x=s.memory x) ∧
   (∀ r,22052≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) ∧
   ticks≤NLABrentKungModularProductProgram.productClock radix e+3*(n/2)+21 := by
 let guarded := branchState radix 7 22017 7 19 s
 have hGuard : guarded.pc=address radix 7 := by
   simp only [guarded,branchState,hInv.zero,hInv.remaining,ite_eq_left hn]
 have hGuardTrace : execute (powerProgram radix) 1 s=some guarded :=
   branch_execute radix 6 7 22017 7 19 (by decide) rfl s hpc
 have hGuardCache : Cache radix e exponent pbase mbase B n guarded :=
   cache_of_frame _ _ _ _ _ _ _ s guarded hInv.toCache (fun _ _ _ => rfl)
 let quotientArgs := prepared radix 7 8 quotientAssignments guarded
 have hQuotientArgsTrace : execute (powerProgram radix) (quotientAssignments.length+1) guarded=
   some quotientArgs := setup_execution radix 7 8 quotientAssignments (by decide) rfl guarded hGuard
 have hQuotientArgsMemory : quotientArgs.memory=s.memory := prepared_memory _ _ _ _ _
 have hQuotientArgsReals : quotientArgs.registers=s.registers := prepared_registers _ _ _ _ _
 have hQuotientArgsCache : Cache radix e exponent pbase mbase B n quotientArgs := by
   apply prepared_cache _ _ _ _ _ _ _ _ _ _ guarded hGuardCache
   intro r hlo hhi
   simp [quotientAssignments,destination]
   omega
 obtain ⟨quotient,hQuotientTrace,hQuotientPc,hHalf,hBit,hQuotientMemory,hQuotientReals,hQuotientIndices⟩ :=
   quotient_trace radix n quotientArgs rfl
     ((quotient_values {guarded with pc := 0}).trans hGuardCache.remaining)
 have hQuotientCache : Cache radix e exponent pbase mbase B n quotient :=
   cache_of_frame _ _ _ _ _ _ _ quotientArgs quotient hQuotientArgsCache
     (fun r hlo _ => hQuotientIndices r (by omega) (by omega) (by omega) (by omega))
 let args := prepared radix 9 10 candidateAssignments quotient
 have hArgsTrace : execute (powerProgram radix) (candidateAssignments.length+1) quotient=some args :=
   setup_execution radix 9 10 candidateAssignments (by decide) rfl quotient hQuotientPc
 have hArgsMemory : args.memory=s.memory :=
   (prepared_memory _ _ _ _ _).trans (hQuotientMemory.trans hQuotientArgsMemory)
 have hArgsCache : Cache radix e exponent pbase mbase B n args := by
   apply prepared_cache _ _ _ _ _ _ _ _ _ _ quotient hQuotientCache
   intro r hlo hhi
   simp [candidateAssignments,destination]
   omega
 obtain ⟨hvHalf,hvBit,hvE,hvLeft,hvRight,hvM,hvOut,hvWork⟩ :=
   candidate_values {quotient with pc := 0}
 obtain ⟨tm,result,hProductTrace,hProductPc,hProductWords,hProductMemory,hProductIndices,
     hProductReals,hProductClock⟩ :=
   product_trace radix 10 11 e B (B+2*e) mbase (B+4*e) (workBase e B) (by decide) rfl hk he
     (by dsimp [workBase];omega) (by dsimp [workBase];omega)
     (by dsimp [workBase];omega) (by dsimp [workBase];omega)
     acc basePoly M hM hDegree hInv.accumulatorDegree hInv.baseDegree args rfl
     (hvE.trans hQuotientCache.degree) (hvLeft.trans hQuotientCache.accumulator)
     (hvRight.trans hQuotientCache.base) (hvM.trans hQuotientCache.modulus)
     (hvOut.trans hQuotientCache.temporary) (hvWork.trans hQuotientCache.work)
     (by simpa only [hArgsMemory] using hInv.accumulatorWords)
     (by simpa only [hArgsMemory] using hInv.baseWords)
     (by simpa only [hArgsMemory] using hInv.modulusWords)
 have hResultCache : Cache radix e exponent pbase mbase B n result :=
   cache_of_frame _ _ _ _ _ _ _ args result hArgsCache
     (fun r hlo _ => hProductIndices r (by omega))
 have hMemory (x : ℕ) (hx : x<B+4*e ∨ B+4*e+2*e≤x)
   (hw : x<workBase e B ∨ workspaceEnd radix e B≤x) : result.memory x=s.memory x := by
   rw [hProductMemory x hx hw,hArgsMemory]
 have hTrace : execute (powerProgram radix)
   (1+(quotientAssignments.length+1)+(3*(n/2)+6)+(candidateAssignments.length+1)+tm) s=some result := by
   rw [execute_add,execute_add,execute_add,execute_add,hGuardTrace,Option.bind_some,
     hQuotientArgsTrace,Option.bind_some,hQuotientTrace,Option.bind_some,hArgsTrace,
     Option.bind_some,hProductTrace]
 refine ⟨_,result,hTrace,hProductPc,hResultCache,?_,?_,hProductWords,?_,?_,?_,hMemory,?_,?_,?_⟩
 · exact (hProductIndices 22019 (by decide)).trans (hvHalf.trans hHalf)
 · exact (hProductIndices 22020 (by decide)).trans (hvBit.trans hBit)
 · intro i hi
   have hW := temp_word_outside_sources e B i hi
   rw [NLAPolynomialPadCopy.readComplex_congr B i
     (hMemory _ (Or.inl hW.1) (Or.inl (by dsimp [workBase];omega)))
     (hMemory _ (Or.inl hW.2.1) (Or.inl (by dsimp [workBase];omega)))]
   exact hInv.accumulatorWords i hi
 · intro i hi
   have hW := temp_word_outside_sources e B i hi
   rw [NLAPolynomialPadCopy.readComplex_congr (B+2*e) i
     (hMemory _ (Or.inl hW.2.2.1) (Or.inl (by dsimp [workBase];omega)))
     (hMemory _ (Or.inl hW.2.2.2) (Or.inl (by dsimp [workBase];omega)))]
   exact hInv.baseWords i hi
 · intro i hi
   have hW := original_word_below_arena (e+1) mbase B i hModulus hi
   rw [NLAPolynomialPadCopy.readComplex_congr mbase i
     (hMemory _ (Or.inl (by omega)) (Or.inl (by dsimp [workBase];omega)))
     (hMemory _ (Or.inl (by omega)) (Or.inl (by dsimp [workBase];omega)))]
   exact hInv.modulusWords i hi
 · intro r hr
   exact (hProductIndices r (by omega)).trans
     ((prepared_index _ _ _ _ _ _ (by simp [candidateAssignments,destination];omega)).trans
       ((hQuotientIndices r (by omega) (by omega) (by omega) (by omega)).trans
         (prepared_index _ _ _ _ _ _ (by simp [quotientAssignments,destination];omega))))
 · intro r hr
   exact (hProductReals r hr).trans
     ((congrFun (prepared_registers radix 9 10 candidateAssignments quotient) r).trans
       ((congrFun hQuotientReals r).trans (congrFun hQuotientArgsReals r)))
 · simp only [quotientAssignments,candidateAssignments,List.length_cons,List.length_nil]
   omega

end NLABrentKungModularPowerCandidate
