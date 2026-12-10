module

public import SpectralRegularisation.Implementation.BrentKungRawModularProductPairWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawModularProductFinish
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
 NLABrentKungRawModularProductProgram NLABrentKungRawModularProductSetup
 NLABrentKungRawModularProductGeometry NLABrentKungRawModularProductData
 NLABrentKungRawModularProductCalls

theorem product_suffix (radix e NP NQ a b m B : ℕ) (hk : 2≤radix) (he : 0<e)
 (hModulus : m+2*(e+1)≤B) (p q M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=address radix 5) (hCache : Cache radix e NP NQ a b m B s)
 (hPWords : ∀ i<e,readComplex s.memory B i=(p%M).coeff i)
 (hQWords : ∀ i<e,readComplex s.memory (rightBase e B) i=(q%M).coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory m i=M.coeff i) :
 ∃ ticks final,execute (rawProductProgram radix) ticks s=some final ∧ final.pc=address radix 8 ∧
   final.indices 0=e ∧ final.indices 16=B ∧ final.indices 17=workspaceEnd radix NP NQ e B ∧
   (∀ i<e,readComplex final.memory B i=((p*q)%M).coeff i) ∧
   (∀ x,(x<B ∨ workspaceEnd radix NP NQ e B≤x) → final.memory x=s.memory x) ∧
   (∀ r,24200≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) ∧
   ticks≤NLABrentKungModularProductProgram.productClock radix e+14 := by
 let args := prepared radix 5 6 productAssignments s
 have hArgsTrace := setup_execution radix 5 6 productAssignments (by decide) rfl s hpc
 have hArgsMemory : args.memory=s.memory := prepared_memory _ _ _ _ _
 have hArgsCache : Cache radix e NP NQ a b m B args := by
   apply prepared_cache radix 5 6 e NP NQ a b m B productAssignments s hCache
   intro r hlo hhi
   simp [productAssignments,destination]
   omega
 obtain ⟨haE,haA,haB,haM,haO,haW⟩ := product_values {s with pc := 0}
 have hOrder := ordered_buffers radix NP NQ e B
 have hA : B+2*e≤productArena radix NP NQ e B := by
   dsimp [rightBase,nodeArena] at hOrder
   omega
 have hB : rightBase e B+2*e≤productArena radix NP NQ e B := by
   rw [hOrder.2.1]
   exact hOrder.2.2.1
 have hMB : m+2*(e+1)≤productArena radix NP NQ e B := by
   exact hModulus.trans (by dsimp [nodeArena] at hOrder;omega)
 have hp : (p%M).degree<(e : WithBot ℕ) := by
   simpa only [Polynomial.degree_eq_natDegree hM.ne_zero,hDegree] using Polynomial.degree_mod_lt p hM.ne_zero
 have hq : (q%M).degree<(e : WithBot ℕ) := by
   simpa only [Polynomial.degree_eq_natDegree hM.ne_zero,hDegree] using Polynomial.degree_mod_lt q hM.ne_zero
 obtain ⟨tp,product,hRun,hProductPc,hWords,hMemory,hIndices,hReals,hClock⟩ :=
   product_trace radix e B (rightBase e B) m B (productArena radix NP NQ e B) hk he
     hA hB hMB hA (p%M) (q%M) M hp hq hM hDegree args rfl
     (haE.trans hCache.degreeValue) (haA.trans hCache.arena) (haB.trans hCache.right)
     (haM.trans hCache.modulusSource) (haO.trans hCache.arena) (haW.trans hCache.product)
     (by simpa only [hArgsMemory] using hPWords) (by simpa only [hArgsMemory] using hQWords)
     (by simpa only [hArgsMemory] using hMWords)
 have hProductCache : Cache radix e NP NQ a b m B product :=
   cache_of_frame _ _ _ _ _ _ _ _ args product hArgsCache (fun r hlo _ => hIndices r (by omega))
 let final := prepared radix 7 8 returnAssignments product
 have hReturnTrace := setup_execution radix 7 8 returnAssignments (by decide) rfl product hProductPc
 obtain ⟨hf0,hf16,hf17⟩ := return_values {product with pc := 0}
 have hFinalMemory : final.memory=product.memory := prepared_memory _ _ _ _ _
 refine ⟨productAssignments.length+1+tp+(returnAssignments.length+1),final,?_,rfl,
   hf0.trans hProductCache.degreeValue,hf16.trans hProductCache.arena,hf17.trans hProductCache.workEnd,?_,?_,?_,?_,?_⟩
 · rw [execute_add,execute_add,hArgsTrace,Option.bind_some,hRun,Option.bind_some,hReturnTrace]
 · intro i hi
   rw [hFinalMemory,hWords i hi,←Polynomial.mul_mod]
 · intro x hx
   have hOutputFrame : x<B ∨ B+2*e≤x := by
     rcases hx with h|h
     · exact Or.inl h
     · exact Or.inr (hA.trans (hOrder.2.2.2.trans h))
   have hWorkFrame : x<productArena radix NP NQ e B ∨
       NLABrentKungModularProductProgram.workspaceEnd radix e (productArena radix NP NQ e B)≤x := by
     rcases hx with h|h
     · exact Or.inl (h.trans_le (by omega))
     · exact Or.inr h
   rw [hFinalMemory,hMemory x hOutputFrame hWorkFrame,hArgsMemory]
 · intro r hr
   exact (prepared_index _ _ _ _ _ _ (by simp [returnAssignments,destination];omega)).trans
     ((hIndices r (by omega)).trans (prepared_index _ _ _ _ _ _ (by simp [productAssignments,destination];omega)))
 · intro r hr
   exact (congrFun (prepared_registers radix 7 8 returnAssignments product) r).trans
     ((hReals r hr).trans (congrFun (prepared_registers radix 5 6 productAssignments s) r))
 · simp only [productAssignments,returnAssignments,List.length_cons,List.length_nil]
   omega

end NLABrentKungRawModularProductFinish
