module

public import SpectralRegularisation.Implementation.BrentKungRepresentativeCallsWork

@[expose] public section

noncomputable section
namespace NLABrentKungRepresentativeExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode NLAExternalUniformMatrixBackend
 NLABrentKungRepresentativeProgram NLABrentKungRepresentativeSetup NLABrentKungRepresentativeCalls

def productEnd (radix NP NQ e B : ℕ) : ℕ :=
 NLABrentKungRawModularProductGeometry.workspaceEnd radix NP NQ e B

def outputBase (backend : UniformBackend) (radix NP NQ e B : ℕ) : ℕ :=
 NLABrentKungCharacteristicSetup.integratedBase backend radix e (productEnd radix NP NQ e B)

def workspaceEnd (backend : UniformBackend) (radix NP NQ e B : ℕ) : ℕ :=
 NLABrentKungCharacteristicSetup.workspaceEnd backend radix e (productEnd radix NP NQ e B)

def representativeClock (backend : UniformBackend) (radix NP NQ e : ℕ) : ℝ :=
 (NLABrentKungRawModularProductExecution.rawClock radix NP NQ e:ℝ)+
   NLABrentKungCharacteristicProgram.characteristicClock backend radix e+17

/-- Ordinary numerator and inverse-coefficient arrays are multiplied/reduced
by actual calls, then passed to the complete executed trace-exp pipeline.
Constructing the inverse coefficient is a separate frontend. -/
theorem representativeProgram_correct (backend : UniformBackend) (radix NP NQ e a b m B : ℕ)
 (hk : 2≤radix) (he : 0<e) (hA : a+2*NP≤B) (hB : b+2*NQ≤B) (hModulus : m+2*(e+1)≤B)
 (p q M : Polynomial ℂ) (hp : p.degree<(NP : WithBot ℕ)) (hq : q.degree<(NQ : WithBot ℕ))
 (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=0) (hInputs : Inputs NP NQ e a b m B s)
 (hPWords : ∀ i<NP,readComplex s.memory a i=p.coeff i)
 (hQWords : ∀ i<NQ,readComplex s.memory b i=q.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory m i=M.coeff i) :
 ∃ ticks final,execute (representativeProgram backend radix) ticks s=some final ∧
   Halted (representativeProgram backend radix) final ∧ final.pc=address backend radix 4 ∧
   (ticks:ℝ)≤representativeClock backend radix NP NQ e ∧ final.indices 0=e+1 ∧
   final.indices 16=outputBase backend radix NP NQ e B ∧
   final.indices 17=workspaceEnd backend radix NP NQ e B ∧
   (∀ i<e+1,readComplex final.memory (outputBase backend radix NP NQ e B) i=
     (NLABrentKungTraceExponentialAlgebra.characteristicFromTraces e M ((p*q)%M)).coeff i) ∧
   (∀ x,(x<B ∨ workspaceEnd backend radix NP NQ e B≤x) → final.memory x=s.memory x) ∧
   (∀ r,25200≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) := by
 let args := prepared backend radix 0 1 productAssignments s
 have hArgsTrace := setup_execution backend radix 0 1 productAssignments (by decide) rfl s
   (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
 have hArgsMemory : args.memory=s.memory := prepared_memory _ _ _ _ _ _
 have hArgsTop : Inputs NP NQ e a b m B args := by
   apply inputs_of_frame NP NQ e a b m B s args hInputs
   intro r hlo hhi
   apply prepared_index
   simp [productAssignments,destination]
   omega
 obtain ⟨haE,haN,haQ,haA,haB,haM,haW⟩ := product_values {s with pc := 0}
 have hProductInput : NLABrentKungRawModularProductData.Inputs e NP NQ a b m B args :=
   ⟨haE.trans hInputs.degreeValue,haN.trans hInputs.leftCount,haQ.trans hInputs.rightCount,
     haA.trans hInputs.leftBase,haB.trans hInputs.rightBase,haM.trans hInputs.modulusBase,haW.trans hInputs.workspace⟩
 obtain ⟨tp,product,hProduct,hProductPc,hProductBase,hProductEnd,hProductWords,hProductMemory,
     hProductIndices,hProductReals,hProductClock⟩ :=
   product_trace backend radix e NP NQ a b m B hk he hA hB hModulus p q M hp hq hM hDegree args rfl hProductInput
     (by simpa only [hArgsMemory] using hPWords) (by simpa only [hArgsMemory] using hQWords)
     (by simpa only [hArgsMemory] using hMWords)
 have hProductTop : Inputs NP NQ e a b m B product :=
   inputs_of_frame _ _ _ _ _ _ _ args product hArgsTop (fun r hlo _ => hProductIndices r (by omega))
 have hMProduct (i : ℕ) (hi : i<e+1) : readComplex product.memory m i=M.coeff i := by
   rw [NLAPolynomialPadCopy.readComplex_congr m i
     (hProductMemory _ (Or.inl (by omega))) (hProductMemory _ (Or.inl (by omega))),hArgsMemory]
   exact hMWords i hi
 let charArgs := prepared backend radix 2 3 characteristicAssignments product
 have hCharArgsTrace := setup_execution backend radix 2 3 characteristicAssignments (by decide) rfl product hProductPc
 have hCharArgsMemory : charArgs.memory=product.memory := prepared_memory _ _ _ _ _ _
 obtain ⟨hcE,hcP,hcM,hcB⟩ := characteristic_values {product with pc := 0}
 have hCharInput : NLABrentKungCharacteristicSetup.Inputs e B m (productEnd radix NP NQ e B) charArgs :=
   ⟨hcE.trans hProductTop.degreeValue,hcP.trans hProductBase,hcM.trans hProductTop.modulusBase,hcB.trans hProductEnd⟩
 have hOrder := NLABrentKungRawModularProductGeometry.ordered_buffers radix NP NQ e B
 have hLow : B≤productEnd radix NP NQ e B := by
   dsimp [productEnd,NLABrentKungRawModularProductGeometry.workspaceEnd,
     NLABrentKungRawModularProductGeometry.productArena,NLABrentKungRawModularProductGeometry.nodeArena]
   omega
 have hProductSpan : B+2*e≤productEnd radix NP NQ e B := by
   dsimp [productEnd,NLABrentKungRawModularProductGeometry.workspaceEnd,
     NLABrentKungRawModularProductGeometry.productArena,NLABrentKungRawModularProductGeometry.nodeArena]
   omega
 have hSupport : ((p*q)%M).degree<(e : WithBot ℕ) := by
   simpa only [Polynomial.degree_eq_natDegree hM.ne_zero,hDegree] using Polynomial.degree_mod_lt (p*q) hM.ne_zero
 obtain ⟨tc,final,hChar,hFinalPc,hCount,hPointer,hEnd,hWords,hCharMemory,hCharIndices,hCharReals,hCharClock⟩ :=
   characteristic_trace backend radix e B m (productEnd radix NP NQ e B) hk he hProductSpan
     (hModulus.trans hLow) ((p*q)%M) M hM hDegree hSupport charArgs rfl hCharInput
     (by simpa only [hCharArgsMemory] using hProductWords) (by simpa only [hCharArgsMemory] using hMProduct)
 refine ⟨productAssignments.length+1+tp+(characteristicAssignments.length+1)+tc,final,?_,
   root_halted backend radix final hFinalPc,hFinalPc,?_,hCount,hPointer,hEnd,hWords,?_,?_,?_⟩
 · rw [execute_add,execute_add,execute_add,hArgsTrace,Option.bind_some,hProduct,
     Option.bind_some,hCharArgsTrace,Option.bind_some,hChar]
 · have hReal : (tp:ℝ)≤(NLABrentKungRawModularProductExecution.rawClock radix NP NQ e:ℝ)+1 := by
     exact_mod_cast hProductClock
   simp only [productAssignments,characteristicAssignments,List.length_cons,List.length_nil,
     Nat.cast_add,Nat.cast_zero,Nat.cast_one]
   unfold representativeClock
   linarith only [hReal,hCharClock]
 · intro x hx
   have hCharFrame : x<productEnd radix NP NQ e B ∨ workspaceEnd backend radix NP NQ e B≤x :=
     hx.imp (fun h => h.trans_le hLow) id
   have hProductFrame : x<B ∨ NLABrentKungRawModularProductGeometry.workspaceEnd radix NP NQ e B≤x := by
     rcases hx with h|h
     · exact Or.inl h
     · exact Or.inr ((NLABrentKungCharacteristicGeometry.bases_ordered backend radix e
         (productEnd radix NP NQ e B)).1.trans
         ((NLABrentKungCharacteristicGeometry.bases_ordered backend radix e (productEnd radix NP NQ e B)).2.1.trans
         ((NLABrentKungCharacteristicGeometry.bases_ordered backend radix e (productEnd radix NP NQ e B)).2.2.1.trans
         ((NLABrentKungCharacteristicGeometry.bases_ordered backend radix e (productEnd radix NP NQ e B)).2.2.2.trans h))))
   rw [hCharMemory x hCharFrame,hCharArgsMemory,hProductMemory x hProductFrame,hArgsMemory]
 · intro r hr
   exact (hCharIndices r (by omega)).trans
     ((prepared_index _ _ _ _ _ _ _ (by simp [characteristicAssignments,destination];omega)).trans
       ((hProductIndices r (by omega)).trans (prepared_index _ _ _ _ _ _ _ (by simp [productAssignments,destination];omega))))
 · intro r hr
   exact (hCharReals r hr).trans ((congrFun (prepared_registers backend radix 2 3 characteristicAssignments product) r).trans
     ((hProductReals r hr).trans (congrFun (prepared_registers backend radix 0 1 productAssignments s) r)))

end NLABrentKungRepresentativeExecution
