module

public import SpectralRegularisation.Implementation.BrentKungRawPowerCallsWork
public import SpectralRegularisation.Implementation.BrentKungRawPowerDataWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawPowerNormalization
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
 NLABrentKungRawPowerProgram NLABrentKungRawPowerSetup NLABrentKungRawPowerGeometry
 NLABrentKungRawPowerCalls NLABrentKungRawPowerData

/-- The modulus copy, degree discovery, monic scaling and all arena arithmetic
are executed from ordinary raw words. The original two inputs are read-only. -/
theorem normalization_prefix (radix NW NV wbase vbase B : ℕ)
 (W v : Polynomial ℂ) (hW : W≠0) (hWSupport : W.degree < (NW : WithBot ℕ))
 (hWBefore : wbase+2*NW≤B) (hVBefore : vbase+2*NV≤B)
 (s : MachineState) (hpc : s.pc=0) (hInput : Inputs NW NV wbase vbase B s)
 (hWWords : ∀ i<NW,readComplex s.memory wbase i=W.coeff i)
 (hVWords : ∀ i<NV,readComplex s.memory vbase i=v.coeff i) :
 ∃ ticks ready,execute (rawPowerProgram radix) ticks s=some ready ∧ ready.pc=address radix 5 ∧
   Cache radix NW NV wbase vbase W.natDegree B ready ∧ ready.indices 7=0 ∧ W.natDegree+1≤NW ∧
   (∀ i<W.natDegree+1,readComplex ready.memory B i=(normalizedModulus W).coeff i) ∧
   (∀ i<NV,readComplex ready.memory vbase i=v.coeff i) ∧
   (∀ x,(x<B ∨ residueBase NW B≤x) → ready.memory x=s.memory x) ∧
   (∀ r,23200≤r → ready.indices r=s.indices r) ∧
   (∀ r,32≤r → ready.registers r=s.registers r) ∧ ticks≤42*NW+55 := by
 let initial := prepared radix 0 1 initialAssignments s
 have hInitialTrace : execute (rawPowerProgram radix) (initialAssignments.length+1) s=some initial :=
   setup_execution radix 0 1 initialAssignments (by decide) rfl s
     (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
 have hInitialInputs : Inputs NW NV wbase vbase B initial := by
   apply prepared_inputs _ _ _ _ _ _ _ _ _ s hInput
   intro r hlo hhi
   simp [initialAssignments,destination]
   omega
 have hInitialMemory : initial.memory=s.memory := prepared_memory _ _ _ _ _
 obtain ⟨hCopyEnd,hCount,hSource,hDest⟩ := initial_values {s with pc := 0}
 have hInitialEnd : initial.indices 23102=residueBase NW B := by
   change (run initialAssignments {s with pc := 0}).indices 23102=residueBase NW B
   rw [hCopyEnd,hInput.arena,hInput.modulusCount]
   rfl
 obtain ⟨tc,copied,hCopyTrace,hCopyPc,hCopyWords,hCopyMemory,hCopyIndices,hCopyReals,hCopyClock⟩ :=
   copy_execution radix 1 2 (2*NW) wbase B (by decide) rfl initial rfl
     (hCount.trans (congrArg (2*·) hInput.modulusCount))
     (hSource.trans hInput.modulusSource) (hDest.trans hInput.arena) (Or.inr hWBefore)
 have hCopiedInputs : Inputs NW NV wbase vbase B copied :=
   inputs_of_frame _ _ _ _ _ initial copied hInitialInputs (fun r hlo _ => hCopyIndices r (by omega))
 have hCopiedWords (i : ℕ) (hi : i<NW) : readComplex copied.memory B i=W.coeff i := by
   calc
     readComplex copied.memory B i=readComplex initial.memory wbase i := by
       apply Complex.ext
       · exact hCopyWords (2*i) (by omega)
       · exact hCopyWords (2*i+1) (by omega)
     _=W.coeff i := by rw [hInitialMemory];exact hWWords i hi
 let args := prepared radix 2 3 normalizationAssignments copied
 have hArgsTrace : execute (rawPowerProgram radix) (normalizationAssignments.length+1) copied=some args :=
   setup_execution radix 2 3 normalizationAssignments (by decide) rfl copied hCopyPc
 have hArgsMemory : args.memory=copied.memory := prepared_memory _ _ _ _ _
 have hArgsInputs : Inputs NW NV wbase vbase B args := by
   apply prepared_inputs _ _ _ _ _ _ _ _ _ copied hCopiedInputs
   intro r hlo hhi
   simp [normalizationAssignments,destination]
   omega
 obtain ⟨hNormCount,hNormBase⟩ := normalization_values {copied with pc := 0}
 obtain ⟨tn,normalized,hNormTrace,hNormPc,hNorm,hNormClock⟩ :=
   normalization_trace radix NW B W args rfl (hNormCount.trans hCopiedInputs.modulusCount)
     (hNormBase.trans hCopiedInputs.arena) hWSupport (by simpa only [hArgsMemory] using hCopiedWords)
 have hNormalizedInputs : Inputs NW NV wbase vbase B normalized :=
   inputs_of_frame _ _ _ _ _ args normalized hArgsInputs
     (fun r hlo _ => hNorm.indices r (by omega) (by omega))
 have hNormalizedEnd : normalized.indices 23102=residueBase NW B := by
   rw [hNorm.indices 23102 (by decide) (by decide)]
   change (prepared radix 2 3 normalizationAssignments copied).indices 23102=residueBase NW B
   rw [prepared_index _ _ _ _ _ _ (by simp [normalizationAssignments,destination]),hCopyIndices 23102 (by decide)]
   exact hInitialEnd
 have hTrueCount : normalized.indices 16=W.natDegree+1 := by
   simpa only [ite_eq_right hW] using hNorm.count
 have hCountLe : W.natDegree+1≤NW := by rw [←hTrueCount];exact hNorm.count_le
 let ready := prepared radix 4 5 (geometryAssignments radix) normalized
 have hGeometryTrace : execute (rawPowerProgram radix) ((geometryAssignments radix).length+1) normalized=some ready :=
   setup_execution radix 4 5 (geometryAssignments radix) (by decide) rfl normalized hNormPc
 have hReadyMemory : ready.memory=normalized.memory := prepared_memory _ _ _ _ _
 obtain ⟨hZero,he,hMq,hD,hU,hE,hEnd⟩ := geometry_values radix {normalized with pc := 0}
 have hReadyCache : Cache radix NW NV wbase vbase W.natDegree B ready := by
   refine ⟨prepared_inputs _ _ _ _ _ _ _ _ _ normalized hNormalizedInputs ?_,?_,?_,?_,?_,?_,?_,?_⟩
   · intro r hlo hhi
     simp [geometryAssignments,destination]
     omega
   · exact (prepared_index _ _ _ _ _ _ (by simp [geometryAssignments,destination])).trans hNormalizedEnd
   · exact he.trans hNorm.degree
   · exact hMq.trans (congrArg (·+1) hNorm.degree)
   · change (run (geometryAssignments radix) {normalized with pc := 0}).indices 23105=nodeArena NW W.natDegree B
     rw [hD,hNormalizedEnd,hNorm.degree]
     rfl
   · change (run (geometryAssignments radix) {normalized with pc := 0}).indices 23106=NW+NV+1
     rw [hU,hNormalizedInputs.modulusCount,hNormalizedInputs.baseCount]
   · change (run (geometryAssignments radix) {normalized with pc := 0}).indices 23108=powerArena radix NW NV W.natDegree B
     rw [hE,hNormalizedEnd,hNorm.degree,hNormalizedInputs.modulusCount,hNormalizedInputs.baseCount]
     rfl
   · change (run (geometryAssignments radix) {normalized with pc := 0}).indices 23110=workspaceEnd radix NW NV W.natDegree B
     rw [hEnd,hNormalizedEnd,hNorm.degree,hNormalizedInputs.modulusCount,hNormalizedInputs.baseCount]
     rfl
 have hFrame (x : ℕ) (hx : x<B ∨ residueBase NW B≤x) : ready.memory x=s.memory x := by
   have hOutside : x<B ∨ B+2*normalized.indices 16≤x := by
     have hBound := Nat.mul_le_mul_left 2 hNorm.count_le
     dsimp [residueBase] at hx
     omega
   rw [hReadyMemory,hNorm.memory x hOutside,hArgsMemory,hCopyMemory x (by simpa only [residueBase] using hx),hInitialMemory]
 have hTrace : execute (rawPowerProgram radix)
   (initialAssignments.length+1+tc+(normalizationAssignments.length+1)+tn+((geometryAssignments radix).length+1))
   s=some ready := by
   rw [execute_add,execute_add,execute_add,execute_add,hInitialTrace,Option.bind_some,hCopyTrace,
     Option.bind_some,hArgsTrace,Option.bind_some,hNormTrace,Option.bind_some,hGeometryTrace]
 refine ⟨_,ready,hTrace,rfl,hReadyCache,hZero,hCountLe,?_,?_,hFrame,?_,?_,?_⟩
 · intro i hi
   rw [hReadyMemory]
   exact hNorm.coefficients i (by rw [hTrueCount];exact hi)
 · intro i hi
   rw [NLAPolynomialPadCopy.readComplex_congr vbase i
     (hFrame _ (Or.inl (by omega))) (hFrame _ (Or.inl (by omega)))]
   exact hVWords i hi
 · intro r hr
   exact (prepared_index _ _ _ _ _ _ (by simp [geometryAssignments,destination];omega)).trans
     ((hNorm.indices r (by omega) (by omega)).trans
       ((prepared_index _ _ _ _ _ _ (by simp [normalizationAssignments,destination];omega)).trans
         ((hCopyIndices r (by omega)).trans
           (prepared_index _ _ _ _ _ _ (by simp [initialAssignments,destination];omega)))))
 · intro r hr
   exact (congrFun (prepared_registers radix 4 5 (geometryAssignments radix) normalized) r).trans
     ((hNorm.registers r (by omega)).trans
       ((congrFun (prepared_registers radix 2 3 normalizationAssignments copied) r).trans
         ((hCopyReals r (by omega)).trans (congrFun (prepared_registers radix 0 1 initialAssignments s) r))))
 · simp only [initialAssignments,normalizationAssignments,geometryAssignments,List.length_cons,List.length_nil]
   omega

end NLABrentKungRawPowerNormalization
