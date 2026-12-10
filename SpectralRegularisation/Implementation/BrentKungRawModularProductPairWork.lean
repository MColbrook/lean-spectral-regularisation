module

public import SpectralRegularisation.Implementation.BrentKungRawModularProductReductionWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawModularProductPair
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
 NLABrentKungRawModularProductProgram NLABrentKungRawModularProductSetup
 NLABrentKungRawModularProductGeometry NLABrentKungRawModularProductData
 NLABrentKungRawModularProductReduction

/-- Both unrestricted operands are actually reduced, in two disjoint buffers.
The second call reuses the node arena and preserves the first remainder. -/
theorem pair_prefix (radix e NP NQ a b m B : ℕ) (hk : 2≤radix)
 (hA : a+2*NP≤B) (hB : b+2*NQ≤B) (hModulus : m+2*(e+1)≤B)
 (p q M : Polynomial ℂ) (hp : p.degree<(NP : WithBot ℕ)) (hq : q.degree<(NQ : WithBot ℕ))
 (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=address radix 1) (hCache : Cache radix e NP NQ a b m B s)
 (hPWords : ∀ i<NP,readComplex s.memory a i=p.coeff i)
 (hQWords : ∀ i<NQ,readComplex s.memory b i=q.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory m i=M.coeff i) :
 ∃ ticks ready,execute (rawProductProgram radix) ticks s=some ready ∧ ready.pc=address radix 5 ∧
   Cache radix e NP NQ a b m B ready ∧
   (∀ i<e,readComplex ready.memory B i=(p%M).coeff i) ∧
   (∀ i<e,readComplex ready.memory (rightBase e B) i=(q%M).coeff i) ∧
   (∀ x,(x<B ∨ productArena radix NP NQ e B≤x) → ready.memory x=s.memory x) ∧
   (∀ r,24200≤r → ready.indices r=s.indices r) ∧
   (∀ r,32≤r → ready.registers r=s.registers r) ∧
   ticks≤NLAPolynomialRemainderNodeCalls.divisionClock radix NP (e+1) e+
     NLAPolynomialRemainderNodeCalls.divisionClock radix NQ (e+1) e+38*e+118 := by
 obtain ⟨hlN,hlU,hlP,hlQ,hlW,hlC,hlO⟩ := left_values {s with pc := 0}
 have hLeftOut (r : ℕ) (hr : 24000≤r) : ∀ x∈leftAssignments,r≠destination x := by
   simp [leftAssignments,destination]
   omega
 have hLow : B≤nodeArena e B := by dsimp [nodeArena];omega
 have hOutLeft : B+2*e≤nodeArena e B := by dsimp [nodeArena];omega
 have hOutRight : rightBase e B+2*e≤nodeArena e B := by dsimp [rightBase,nodeArena];omega
 obtain ⟨tl,left,heLeft,hLeftPc,hLeftCache,hLeftWords,hLeftMemory,hLeftIndices,hLeftReals,hLeftClock⟩ :=
   reduction_prefix radix 1 e NP NQ a b m B NP a B hk (by decide) (by decide)
     leftAssignments rfl rfl hLeftOut (hA.trans hLow) (hModulus.trans hLow) hOutLeft
     (left_node_end_le radix NP NQ e B) p M hp hM hDegree s hpc hCache
     (hlN.trans hCache.leftCount) (hlU.trans hCache.trueCount) (hlP.trans hCache.leftSource)
     (hlQ.trans hCache.modulusSource) (hlW.trans hCache.node) (hlC.trans hCache.degreeValue)
     (hlO.trans hCache.arena) hPWords hMWords
 have hQLeft (i : ℕ) (hi : i<NQ) : readComplex left.memory b i=q.coeff i := by
   rw [NLAPolynomialPadCopy.readComplex_congr b i
     (hLeftMemory _ (Or.inl (by omega)) (Or.inl (by omega)))
     (hLeftMemory _ (Or.inl (by omega)) (Or.inl (by omega)))]
   exact hQWords i hi
 have hMLeft (i : ℕ) (hi : i<e+1) : readComplex left.memory m i=M.coeff i := by
   rw [NLAPolynomialPadCopy.readComplex_congr m i
     (hLeftMemory _ (Or.inl (by omega)) (Or.inl (by omega)))
     (hLeftMemory _ (Or.inl (by omega)) (Or.inl (by omega)))]
   exact hMWords i hi
 obtain ⟨hrN,hrU,hrP,hrQ,hrW,hrC,hrO⟩ := right_values {left with pc := 0}
 have hRightOut (r : ℕ) (hr : 24000≤r) : ∀ x∈rightAssignments,r≠destination x := by
   simp [rightAssignments,destination]
   omega
 obtain ⟨tr,ready,heRight,hReadyPc,hReadyCache,hRightWords,hRightMemory,hRightIndices,hRightReals,hRightClock⟩ :=
   reduction_prefix radix 3 e NP NQ a b m B NQ b (rightBase e B) hk (by decide) (by decide)
     rightAssignments rfl rfl hRightOut (hB.trans hLow) (hModulus.trans hLow) hOutRight
     (right_node_end_le radix NP NQ e B) q M hq hM hDegree left hLeftPc hLeftCache
     (hrN.trans hLeftCache.rightCount) (hrU.trans hLeftCache.trueCount) (hrP.trans hLeftCache.rightSource)
     (hrQ.trans hLeftCache.modulusSource) (hrW.trans hLeftCache.node) (hrC.trans hLeftCache.degreeValue)
     (hrO.trans hLeftCache.right) hQLeft hMLeft
 refine ⟨tl+tr,ready,?_,hReadyPc,hReadyCache,?_,hRightWords,?_,?_,?_,?_⟩
 · rw [execute_add,heLeft,Option.bind_some,heRight]
 · intro i hi
   rw [NLAPolynomialPadCopy.readComplex_congr B i
     (hRightMemory _ (Or.inl (by dsimp [rightBase];omega)) (Or.inl (by omega)))
     (hRightMemory _ (Or.inl (by dsimp [rightBase];omega)) (Or.inl (by omega)))]
   exact hLeftWords i hi
 · intro x hx
   have hArena : x<nodeArena e B ∨ productArena radix NP NQ e B≤x := by
     rcases hx with h|h
     · exact Or.inl (h.trans_le hLow)
     · exact Or.inr h
   have hRight : x<rightBase e B ∨ rightBase e B+2*e≤x := by
     have hOrder := ordered_buffers radix NP NQ e B
     dsimp [rightBase,nodeArena] at *
     omega
   have hLeft : x<B ∨ B+2*e≤x := by
     have hOrder := ordered_buffers radix NP NQ e B
     dsimp [rightBase,nodeArena] at *
     omega
   rw [hRightMemory x hRight hArena,hLeftMemory x hLeft hArena]
 · intro r hr
   exact (hRightIndices r hr).trans (hLeftIndices r hr)
 · intro r hr
   exact (hRightReals r hr).trans (hLeftReals r hr)
 · simp only [leftAssignments,rightAssignments,List.length_cons,List.length_nil] at hLeftClock hRightClock
   omega

end NLABrentKungRawModularProductPair
