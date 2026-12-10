module

public import SpectralRegularisation.Implementation.BrentKungModularPowerCacheWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularPowerInitialization
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
 NLABrentKungModularPowerProgram NLABrentKungModularPowerSetup
 NLABrentKungModularPowerCalls NLABrentKungModularPowerData NLABrentKungModularPowerCache

/-- Copies the ordinary base, clears the accumulator, and actually writes its
constant coefficient one. No initialized buffer or execution witness is input. -/
theorem initialization_trace (radix e exponent pbase mbase B : ℕ) (he : 0<e)
 (hSource : pbase+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
 (p M : Polynomial ℂ) (hp : p.degree < (e : WithBot ℕ))
 (s : MachineState) (hpc : s.pc=0) (hInput : Inputs e exponent pbase mbase B s)
 (hPWords : ∀ i<e,readComplex s.memory pbase i=p.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
 ∃ ticks ready,execute (powerProgram radix) ticks s=some ready ∧
   ready.pc=address radix 6 ∧
   Invariant radix e exponent pbase mbase B exponent M 1 p s ready ∧
   ticks≤20*e+40 := by
 let initial := prepared radix 0 1 (initialAssignments radix) s
 have hInitialTrace : execute (powerProgram radix) ((initialAssignments radix).length+1) s=
   some initial := setup_execution radix 0 1 (initialAssignments radix) (by decide) rfl s
     (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
 have hInitialCache := initial_cache radix e exponent pbase mbase B s hInput
 have hInitialMemory : initial.memory=s.memory := prepared_memory _ _ _ _ _
 obtain ⟨hZero,hOne,hWords,hAcc,hBase,hTemp,hWork,hN,hEnd,hCount,hSrc,hDst⟩ :=
   initial_values radix {s with pc := 0}
 obtain ⟨tc,copied,hCopyTrace,hCopyPc,hCopyWords,hCopyMemory,hCopyIndices,hCopyReals,hCopyClock⟩ :=
   copy_execution radix 1 2 (2*e) pbase (B+2*e) (by decide) rfl initial rfl
     (hCount.trans (congrArg (2*·) hInput.degree)) (hSrc.trans hInput.source)
     (by change (run (initialAssignments radix) {s with pc := 0}).indices 16=B+2*e
         rw [hDst,hInput.arena,hInput.degree]) (Or.inr (by omega))
 have hCopiedCache : Cache radix e exponent pbase mbase B exponent copied :=
   cache_of_frame _ _ _ _ _ _ _ initial copied hInitialCache
     (fun r hlo _ => hCopyIndices r (by omega))
 have hCopiedWords (i : ℕ) (hi : i<e) : readComplex copied.memory (B+2*e) i=p.coeff i := by
   calc
     readComplex copied.memory (B+2*e) i=readComplex initial.memory pbase i := by
       apply Complex.ext
       · exact hCopyWords (2*i) (by omega)
       · exact hCopyWords (2*i+1) (by omega)
     _=p.coeff i := by rw [hInitialMemory];exact hPWords i hi
 let zeroArgs := prepared radix 2 3 zeroAssignments copied
 have hZeroArgsTrace : execute (powerProgram radix) (zeroAssignments.length+1) copied=some zeroArgs :=
   setup_execution radix 2 3 zeroAssignments (by decide) rfl copied hCopyPc
 have hZeroArgsMemory : zeroArgs.memory=copied.memory := prepared_memory _ _ _ _ _
 have hZeroArgsCache : Cache radix e exponent pbase mbase B exponent zeroArgs := by
   apply prepared_cache _ _ _ _ _ _ _ _ _ _ copied hCopiedCache
   intro r hlo hhi
   simp [zeroAssignments,destination]
   omega
 obtain ⟨hzCount,hzBase⟩ := zero_values {copied with pc := 0}
 obtain ⟨tz,zero,hZeroTrace,hZeroPc,hZeroWords,hZeroMemory,hZeroIndices,hZeroReals,hZeroClock⟩ :=
   zero_trace radix (2*e) B zeroArgs rfl (hzCount.trans hCopiedCache.words)
     (hzBase.trans hCopiedCache.accumulator)
 have hZeroCache : Cache radix e exponent pbase mbase B exponent zero :=
   cache_of_frame _ _ _ _ _ _ _ zeroArgs zero hZeroArgsCache
     (fun r hlo _ => hZeroIndices r (by omega))
 let oneArgs := prepared radix 4 5 oneAssignments zero
 have hOneArgsTrace : execute (powerProgram radix) (oneAssignments.length+1) zero=some oneArgs :=
   setup_execution radix 4 5 oneAssignments (by decide) rfl zero hZeroPc
 have hOneArgsMemory : oneArgs.memory=zero.memory := prepared_memory _ _ _ _ _
 have hOneArgsCache : Cache radix e exponent pbase mbase B exponent oneArgs := by
   apply prepared_cache _ _ _ _ _ _ _ _ _ _ zero hZeroCache
   intro r hlo hhi
   simp [oneAssignments,destination]
   omega
 have hOneArgsZero : ∀ i<e,readComplex oneArgs.memory B i=0 := by
   intro i hi
   rw [hOneArgsMemory]
   apply Complex.ext
   · exact hZeroWords (2*i) (by omega)
   · exact hZeroWords (2*i+1) (by omega)
 obtain ⟨ready,hReadyTrace,hReadyPc,hReadyWords,hReadyMemory,hReadyIndices,hReadyReals⟩ :=
   one_trace radix e B oneArgs rfl he
     ((one_values {zero with pc := 0}).trans hZeroCache.accumulator) hOneArgsZero
 have hReadyCache : Cache radix e exponent pbase mbase B exponent ready :=
   cache_of_frame _ _ _ _ _ _ _ oneArgs ready hOneArgsCache (fun r _ _ => hReadyIndices r)
 have hWorkEnd := work_le_end radix e B
 have hFrame (x : ℕ) (hx : x<B ∨ workspaceEnd radix e B≤x) : ready.memory x=s.memory x := by
   have hOutsideCopy : x<B+2*e ∨ B+2*e+2*e≤x := by
     dsimp [workBase] at hWorkEnd
     omega
   have hOutsideZero : x<B ∨ B+2*e≤x := by
     dsimp [workBase] at hWorkEnd
     omega
   rw [hReadyMemory x (by dsimp [workBase] at hWorkEnd;omega),hOneArgsMemory,
     hZeroMemory x hOutsideZero,hZeroArgsMemory,hCopyMemory x hOutsideCopy,hInitialMemory]
 have hReadyBase (i : ℕ) (hi : i<e) : readComplex ready.memory (B+2*e) i=p.coeff i := by
   have hSame (x : ℕ) (hx : B+2*e≤x) : ready.memory x=copied.memory x := by
     rw [hReadyMemory x (by omega),hOneArgsMemory,hZeroMemory x (Or.inr hx),hZeroArgsMemory]
   rw [NLAPolynomialPadCopy.readComplex_congr (B+2*e) i
     (hSame _ (by omega)) (hSame _ (by omega))]
   exact hCopiedWords i hi
 have hOneDegree : (1 : Polynomial ℂ).degree < (e : WithBot ℕ) := by
   rw [Polynomial.degree_one]
   exact_mod_cast he
 have hTrace : execute (powerProgram radix)
   ((initialAssignments radix).length+1+tc+(zeroAssignments.length+1)+tz+(oneAssignments.length+1)+3)
   s=some ready := by
   rw [execute_add,execute_add,execute_add,execute_add,execute_add,hInitialTrace,
     Option.bind_some,hCopyTrace,Option.bind_some,hZeroArgsTrace,Option.bind_some,hZeroTrace,
     Option.bind_some,hOneArgsTrace,Option.bind_some,hReadyTrace]
 refine ⟨_,ready,hTrace,hReadyPc,?_,?_⟩
 · refine ⟨hReadyCache,?_,hOneDegree,hp,hReadyWords,hReadyBase,?_,hFrame,?_,?_⟩
   · rw [hReadyIndices 7]
     change (run oneAssignments {zero with pc := 0}).indices 7=0
     simp [oneAssignments,run,applyAssignment,value,destination]
   · intro i hi
     obtain ⟨hRe,hIm⟩ := original_word_below_arena (e+1) mbase B i hModulus hi
     rw [NLAPolynomialPadCopy.readComplex_congr mbase i
       (hFrame _ (Or.inl hRe)) (hFrame _ (Or.inl hIm))]
     exact hMWords i hi
   · intro r hr
     exact (hReadyIndices r).trans
       ((prepared_index _ _ _ _ _ _ (by simp [oneAssignments,destination];omega)).trans
         ((hZeroIndices r (by omega)).trans
           ((prepared_index _ _ _ _ _ _ (by simp [zeroAssignments,destination];omega)).trans
             ((hCopyIndices r (by omega)).trans
               (prepared_index _ _ _ _ _ _ (by simp [initialAssignments,destination];omega))))))
   · intro r hr
     exact (hReadyReals r (by omega)).trans
       ((congrFun (prepared_registers radix 4 5 oneAssignments zero) r).trans
         ((hZeroReals r (by omega)).trans
           ((congrFun (prepared_registers radix 2 3 zeroAssignments copied) r).trans
             ((hCopyReals r (by omega)).trans
               (congrFun (prepared_registers radix 0 1 (initialAssignments radix) s) r)))))
 · simp only [initialAssignments,zeroAssignments,oneAssignments,List.length_cons,List.length_nil] at *
   omega

end NLABrentKungModularPowerInitialization
