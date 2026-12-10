module

public import SpectralRegularisation.Implementation.BrentKungModularProductCallsWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularProductExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLABrentKungModularProductProgram NLABrentKungModularProductSetup
  NLABrentKungModularProductCalls Polynomial

/-- Ordinary operands and a monic modulus are the only polynomial inputs.
The product, division remainder, cropped table, workspace and trace are derived.
Output may alias input words; persistent-table clients must choose separation. -/
theorem modularProductProgram_correct (k e a b m output B : ℕ) (hk : 2 ≤ k) (he : 0 < e)
    (hA : a+2*e ≤ B) (hB : b+2*e ≤ B)
    (hModulus : m+2*(e+1) ≤ B) (hOutput : output+2*e ≤ B)
    (p q M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (hp : p.degree < (e : WithBot ℕ)) (hq : q.degree < (e : WithBot ℕ))
    (s : MachineState) (hpc : s.pc=0)
    (hE : s.indices 2500=e) (hLeft : s.indices 2501=a) (hRight : s.indices 2502=b)
    (hMBase : s.indices 2503=m) (hOut : s.indices 2504=output) (hWork : s.indices 2505=B)
    (hPWords : ∀ i<e,readComplex s.memory a i=p.coeff i)
    (hQWords : ∀ i<e,readComplex s.memory b i=q.coeff i)
    (hMWords : ∀ i<e+1,readComplex s.memory m i=M.coeff i) :
    ∃ ticks final, execute (modularProductProgram k) ticks s=some final ∧
      Halted (modularProductProgram k) final ∧ final.pc=address k 5 ∧ ticks≤productClock k e ∧
      final.indices 0=e ∧ final.indices 16=output ∧ final.indices 2540=workspaceEnd k e B ∧
      (∀ i<e,readComplex final.memory output i=((p*q)%M).coeff i) ∧
      (∀ x,(x<output ∨ output+2*e≤x) →
        (x<B ∨ workspaceEnd k e B≤x) → final.memory x=s.memory x) ∧
      (∀ r,2560≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  let args := prepared k 0 1 (productAssignments k) s
  have heArgs : execute (modularProductProgram k) ((productAssignments k).length+1) s=some args :=
    setup_execution k 0 1 (productAssignments k) (by decide) rfl s (by simpa [address] using hpc)
  obtain ⟨hv0,hv1,hv15,hv16,hv17,hv18,hvN,hvMq,hvD,hvEnd⟩ := product_values k {s with pc := 0}
  have hArgsRaw (r : ℕ) (hLo : 2500≤r) (hHi : r≤2505) : args.indices r=s.indices r := by
    apply prepared_index
    simp [productAssignments,destination]
    omega
  have hArgsN : args.indices 2524=productCount e := hvN.trans (congrArg productCount hE)
  have hArgsMq : args.indices 2525=e+1 := hvMq.trans (congrArg (·+1) hE)
  have hArgsD : args.indices 2530=divisionBase k e B := by
    rw [show args.indices 2530=divisionBase k (s.indices 2500) (s.indices 2505) from hvD,hE,hWork]
  have hArgsEnd : args.indices 2540=workspaceEnd k e B := by
    rw [show args.indices 2540=workspaceEnd k (s.indices 2500) (s.indices 2505) from hvEnd,hE,hWork]
  have hArgsMemory : args.memory=s.memory := prepared_memory k 0 1 (productAssignments k) s
  obtain ⟨tp,product,heProduct,hPcProduct,hProductWords,hProductMemory,hProductIndices,hProductRegisters,hProductClock⟩ :=
    multiplication_trace k e a b B hk he hA hB p q hp hq args rfl
      (hv0.trans hE) (hv15.trans hLeft) (hv16.trans hRight) (hv17.trans hWork)
      (by rw [show args.indices 18=s.indices 2505+4*s.indices 2500 from hv18,hWork,hE])
      (by simpa only [hArgsMemory] using hPWords) (by simpa only [hArgsMemory] using hQWords)
  have hProductRaw (r : ℕ) (hLo : 2500≤r) (hHi : r≤2505) : product.indices r=s.indices r :=
    (hProductIndices r (by omega)).trans (hArgsRaw r hLo hHi)
  have hMProduct (i : ℕ) (hi : i<e+1) : readComplex product.memory m i=M.coeff i := by
    have hSame := NLAPolynomialPadCopy.readComplex_congr m i
      (hProductMemory (m+2*i) (Or.inl (by omega)))
      (hProductMemory (m+2*i+1) (Or.inl (by omega)))
    rw [hSame,hArgsMemory]
    exact hMWords i hi
  let remArgs := prepared k 2 3 remainderAssignments product
  have heRemArgs : execute (modularProductProgram k) (remainderAssignments.length+1) product=some remArgs :=
    setup_execution k 2 3 remainderAssignments (by decide) rfl product hPcProduct
  obtain ⟨hrN,hrMq,hrP,hrM,hrWork,hrC,hrOut⟩ := remainder_values {product with pc := 0}
  have hRN : remArgs.indices 2300=productCount e :=
    hrN.trans ((hProductIndices 2524 (by decide)).trans hArgsN)
  have hRMq : remArgs.indices 2301=e+1 :=
    hrMq.trans ((hProductIndices 2525 (by decide)).trans hArgsMq)
  have hRP : remArgs.indices 2302=B :=
    hrP.trans ((hProductRaw 2505 (by decide) (by decide)).trans hWork)
  have hRM : remArgs.indices 2303=m :=
    hrM.trans ((hProductRaw 2503 (by decide) (by decide)).trans hMBase)
  have hRW : remArgs.indices 2304=divisionBase k e B :=
    hrWork.trans ((hProductIndices 2530 (by decide)).trans hArgsD)
  have hRC : remArgs.indices 2305=e :=
    hrC.trans ((hProductRaw 2500 (by decide) (by decide)).trans hE)
  have hROut : remArgs.indices 2306=output :=
    hrOut.trans ((hProductRaw 2504 (by decide) (by decide)).trans hOut)
  have hRemArgsMemory : remArgs.memory=product.memory := prepared_memory k 2 3 remainderAssignments product
  obtain ⟨tr,remainder,heRemainder,hPcRemainder,hRemainderWords,hRemainderMemory,hRemainderIndices,hRemainderRegisters,hRemainderClock⟩ :=
    remainder_trace k e m output B hk he hModulus hOutput (p*q) M hM hDegree
      (product_support e p q hp hq) remArgs rfl hRN hRMq hRP hRM hRW hRC hROut
      (by simpa only [hRemArgsMemory] using hProductWords)
      (by simpa only [hRemArgsMemory] using hMProduct)
  have hRemArgsHigh (r : ℕ) (hr : 2500≤r) : remArgs.indices r=product.indices r := by
    apply prepared_index
    simp [remainderAssignments,destination]
    omega
  have hRemainderRaw (r : ℕ) (hLo : 2500≤r) (hHi : r≤2505) : remainder.indices r=s.indices r :=
    (hRemainderIndices r (by omega)).trans ((hRemArgsHigh r hLo).trans (hProductRaw r hLo hHi))
  let final := prepared k 4 5 returnAssignments remainder
  have heFinal : execute (modularProductProgram k) (returnAssignments.length+1) remainder=some final :=
    setup_execution k 4 5 returnAssignments (by decide) rfl remainder hPcRemainder
  obtain ⟨hf0,hf16⟩ := return_values {remainder with pc := 0}
  have hFinalMemory : final.memory=remainder.memory := prepared_memory k 4 5 returnAssignments remainder
  have hFinalEnd : final.indices 2540=workspaceEnd k e B :=
    (prepared_index k 4 5 2540 returnAssignments remainder (by simp [returnAssignments,destination])).trans
      ((hRemainderIndices 2540 (by decide)).trans ((hRemArgsHigh 2540 (by decide)).trans
        ((hProductIndices 2540 (by decide)).trans hArgsEnd)))
  have hDLe : divisionBase k e B≤workspaceEnd k e B := by
    have hLow : divisionBase k e B≤NLAPolynomialRemainderNodeCalls.workspaceEnd k (productCount e) (divisionBase k e B) e := by
      unfold NLAPolynomialRemainderNodeCalls.workspaceEnd
      omega
    exact hLow.trans (remainder_workspace_le k e B he)
  have hTrace : execute (modularProductProgram k)
      ((productAssignments k).length+1+tp+(remainderAssignments.length+1)+tr+(returnAssignments.length+1)) s=some final := by
    rw [execute_add,execute_add,execute_add,execute_add,heArgs,Option.bind_some,heProduct,
      Option.bind_some,heRemArgs,Option.bind_some,heRemainder,Option.bind_some,heFinal]
  refine ⟨_,final,hTrace,root_halted k final rfl,rfl,?_,
    hf0.trans ((hRemainderRaw 2500 (by decide) (by decide)).trans hE),
    hf16.trans ((hRemainderRaw 2504 (by decide) (by decide)).trans hOut),hFinalEnd,?_,?_,?_,?_⟩
  · unfold productClock
    omega
  · simpa only [hFinalMemory] using hRemainderWords
  · intro x hOutputFrame hWorkspace
    rw [hFinalMemory,hRemainderMemory x hOutputFrame hWorkspace,hRemArgsMemory,
      hProductMemory x (by rcases hWorkspace with h|h;exact Or.inl h;exact Or.inr (hDLe.trans h)),hArgsMemory]
  · intro r hr
    exact (prepared_index k 4 5 r returnAssignments remainder (by simp [returnAssignments,destination];omega)).trans
      ((hRemainderIndices r (by omega)).trans ((hRemArgsHigh r (by omega)).trans
        ((hProductIndices r (by omega)).trans
          (prepared_index k 0 1 r (productAssignments k) s (by simp [productAssignments,destination];omega)))))
  · intro r hr
    exact (congrFun (prepared_registers k 4 5 returnAssignments remainder) r).trans
      ((hRemainderRegisters r hr).trans ((congrFun (prepared_registers k 2 3 remainderAssignments product) r).trans
        ((hProductRegisters r hr).trans (congrFun (prepared_registers k 0 1 (productAssignments k) s) r))))

end NLABrentKungModularProductExecution
