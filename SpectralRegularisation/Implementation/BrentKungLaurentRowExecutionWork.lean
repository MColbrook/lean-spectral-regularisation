module

public import SpectralRegularisation.Implementation.BrentKungLaurentRowPrefixExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentRowExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree Polynomial
  NLABrentKungLaurentRowProgram NLABrentKungLaurentRowSetup NLABrentKungLaurentRowCalls
  NLABrentKungLaurentRowData NLABrentKungLaurentRowPrefixExecution

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem rowProgram_correct (radix e qbase mbase dbase inverse P output B : ℕ)
    (hk : 2≤radix) (he : 0<e)
    (hCapacity : P=NLABrentKungLaurentPreparationProgram.capacity e)
    (hQBefore : qbase+2*e≤B) (hMBefore : mbase+2*(e+1)≤B) (hDBefore : dbase+2*e≤B)
    (hInverseBefore : inverse+2*P≤B) (hOutputBefore : output+2*e≤B)
    (q M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) (hq : q.degree<(e : WithBot ℕ))
    (s : MachineState) (hpc : s.pc=0) (hInput : Inputs e qbase mbase dbase inverse P output B s)
    (hQWords : ∀ i<e,readComplex s.memory qbase i=q.coeff i)
    (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i)
    (hDWords : ∀ i<e,readComplex s.memory dbase i=(derivative M).coeff i)
    (hGWords : ∀ i<P,readComplex s.memory inverse i=(inversePolynomial e M).coeff i) :
    ∃ ticks final,execute (rowProgram radix) ticks s=some final ∧
      Halted (rowProgram radix) final ∧ final.pc=address radix 11 ∧ ticks≤rowClock radix e P ∧
      final.indices 0=e ∧ final.indices 16=output ∧ final.indices 17=workspaceEnd radix e P B ∧
      (∀ i<e,readComplex final.memory output i=
        (NLABrentKungLaurentAlgebra.laurentRow e ((derivative M*q)%M) M).coeff i) ∧
      (∀ x,(x<output ∨ output+2*e≤x) → (x<B ∨ workspaceEnd radix e P B≤x) →
        final.memory x=s.memory x) ∧
      (∀ r,2960≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  let A := (derivative M*q)%M
  let F := reflect (e-1) A
  let G := inversePolynomial e M
  have hP1 : e+1≤P := by
    rw [hCapacity]
    unfold NLABrentKungLaurentPreparationProgram.capacity NLATruncatedReciprocalMachine.workCapacity
    simpa only [Nat.max_self] using Nat.le_pow_clog (by decide : 1<2) (e+1)
  have hP : e≤P := by omega
  have hPositive : 0<P := by omega
  have hA : A.degree<(e : WithBot ℕ) := by
    simpa only [degree_eq_natDegree hM.ne_zero,hDegree] using degree_mod_lt (derivative M*q) hM.ne_zero
  have hF : F.degree<(P : WithBot ℕ) :=
    (NLANewtonDivisionAlgebra.reflect_support e A he hA).trans_le (by exact_mod_cast hP)
  have hG : G.degree<(P : WithBot ℕ) := by
    rw [hCapacity]
    exact inversePolynomial_support e M
  obtain ⟨tf,ready,hPrefix,hReadyPc,hReadyData,hFWords,hPrefixMemory,hPrefixIndices,hPrefixRegisters,hPrefixClock⟩ :=
    prefix_execution radix e qbase mbase dbase inverse P output B hk he hP hQBefore hMBefore hDBefore
      q M hM hDegree hq s hpc hInput hQWords hMWords hDWords
  have hLowProduct : B≤productBase radix e P B := by
    have h := modular_before_reversed radix e B
    unfold productBase paddedBase modularWorkspace at *
    omega
  let productArgs := prepared radix 6 productAssignments ready
  have hProductArgsTrace : execute (rowProgram radix) (productAssignments.length+1) ready=some productArgs :=
    setup_execution radix 6 productAssignments (by decide) rfl ready hReadyPc
  have hProductArgsData : Data radix e qbase mbase dbase inverse P output B productArgs :=
    hReadyData.prepared _ _ _ _ _ _ _ _ _ _ productAssignments ready (by decide)
  have hProductArgsMemory : productArgs.memory=ready.memory := prepared_memory _ _ _ _
  obtain ⟨hP0,hP1Arg,hPA,hPB,hPO,hPS⟩ := product_values {ready with pc := 0}
  have hGReady (i : ℕ) (hi : i<P) : readComplex ready.memory inverse i=G.coeff i := by
    rw [NLAPolynomialPadCopy.readComplex_congr inverse i
      (hPrefixMemory _ (Or.inl (by omega))) (hPrefixMemory _ (Or.inl (by omega)))]
    exact hGWords i hi
  obtain ⟨tm,product,hProductTrace,hProductPc,hProductWords,hProductMemory,hProductIndices,hProductRegisters,hProductClock⟩ :=
    product_trace radix P (paddedBase radix e B) inverse (productBase radix e P B) hk hPositive
      (by unfold productBase;omega) (hInverseBefore.trans hLowProduct) F G hF hG productArgs rfl
      (hP0.trans hReadyData.capacityValue) (hPA.trans hReadyData.padded) (hPB.trans hReadyData.inverseSource)
      (hPO.trans hReadyData.product) (hPS.trans hReadyData.scratch)
      (by simpa only [hProductArgsMemory] using hFWords) (by simpa only [hProductArgsMemory] using hGReady)
  have hProductData : Data radix e qbase mbase dbase inverse P output B product :=
    hProductArgsData.transfer _ _ _ _ _ _ _ _ _ (fun r hr => hProductIndices r (by omega))
  let cropArgs := prepared radix 8 cropAssignments product
  have hCropArgsTrace : execute (rowProgram radix) (cropAssignments.length+1) product=some cropArgs :=
    setup_execution radix 8 cropAssignments (by decide) rfl product hProductPc
  have hCropArgsData : Data radix e qbase mbase dbase inverse P output B cropArgs :=
    hProductData.prepared _ _ _ _ _ _ _ _ _ _ cropAssignments product (by decide)
  have hCropArgsMemory : cropArgs.memory=product.memory := prepared_memory _ _ _ _
  obtain ⟨hCE,hCPrefix,hCS,hCO⟩ := crop_values {product with pc := 0}
  obtain ⟨tc,cropped,hCropTrace,hCroppedPc,hCropWords,hCropMemory,hCropIndices,hCropRegisters,hCropClock⟩ :=
    crop_trace radix e (productBase radix e P B) output (hOutputBefore.trans hLowProduct) (F*G) cropArgs rfl
      (hCE.trans hProductData.degree) (hCPrefix.trans hProductData.degree)
      (hCS.trans hProductData.product) (hCO.trans hProductData.outputBase)
      (by intro i hi;rw [hCropArgsMemory];exact hProductWords i (by omega))
  have hCroppedData : Data radix e qbase mbase dbase inverse P output B cropped :=
    hCropArgsData.transfer _ _ _ _ _ _ _ _ _ (fun r hr => hCropIndices r (by omega))
  let final := prepared radix 10 returnAssignments cropped
  have hReturnTrace : execute (rowProgram radix) (returnAssignments.length+1) cropped=some final :=
    setup_execution radix 10 returnAssignments (by decide) rfl cropped hCroppedPc
  have hFinalMemory : final.memory=cropped.memory := prepared_memory _ _ _ _
  obtain ⟨hCount,hBase,hEnd⟩ := return_values {cropped with pc := 0}
  have hTrace : execute (rowProgram radix)
      (tf+(productAssignments.length+1)+tm+(cropAssignments.length+1)+tc+(returnAssignments.length+1)) s=some final := by
    rw [execute_add,execute_add,execute_add,execute_add,execute_add,hPrefix,Option.bind_some,hProductArgsTrace,
      Option.bind_some,hProductTrace,Option.bind_some,hCropArgsTrace,Option.bind_some,hCropTrace,
      Option.bind_some,hReturnTrace]
  refine ⟨_,final,hTrace,root_halted radix final rfl,rfl,?_,hCount.trans hCroppedData.degree,
    hBase.trans hCroppedData.outputBase,hEnd.trans hCroppedData.finish,?_,?_,?_,?_⟩
  · unfold rowClock
    simp only [productAssignments,cropAssignments,returnAssignments,List.length_cons,List.length_nil]
    omega
  · intro i hi
    rw [hFinalMemory]
    exact (hCropWords i hi).trans (NLABrentKungLaurentPrefix.row_approximation_prefix e A M hM i hi)
  · intro x hx hw
    have hProductFrame : x<productBase radix e P B ∨
        productBase radix e P B+4*P+NLAToomRootExecution.scratchWords radix P≤x := by
      rcases hw with h|h
      · exact Or.inl (h.trans_le hLowProduct)
      · exact Or.inr h
    rw [hFinalMemory,hCropMemory x hx,hCropArgsMemory,hProductMemory x hProductFrame,hProductArgsMemory]
    exact hPrefixMemory x hw
  · intro r hr
    exact (prepared_index _ _ _ _ _ (by simp [returnAssignments,destination];omega)).trans
      ((hCropIndices r (by omega)).trans
        ((prepared_index _ _ _ _ _ (by simp [cropAssignments,destination];omega)).trans
          ((hProductIndices r (by omega)).trans
            ((prepared_index _ _ _ _ _ (by simp [productAssignments,destination];omega)).trans
              (hPrefixIndices r hr)))))
  · intro r hr
    exact (congrFun (prepared_registers radix 10 returnAssignments cropped) r).trans
      ((hCropRegisters r (by omega)).trans
        ((congrFun (prepared_registers radix 8 cropAssignments product) r).trans
          ((hProductRegisters r hr).trans
            ((congrFun (prepared_registers radix 6 productAssignments ready) r).trans (hPrefixRegisters r hr)))))

end NLABrentKungLaurentRowExecution

