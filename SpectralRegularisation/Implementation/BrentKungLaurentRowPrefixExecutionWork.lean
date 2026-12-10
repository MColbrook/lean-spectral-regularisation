module

public import SpectralRegularisation.Implementation.BrentKungLaurentRowDataWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentRowPrefixExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree Polynomial
  NLABrentKungLaurentRowProgram NLABrentKungLaurentRowSetup NLABrentKungLaurentRowCalls
  NLABrentKungLaurentRowData

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem prefix_execution (radix e qbase mbase dbase inverse P output B : ℕ)
    (hk : 2≤radix) (he : 0<e) (hP : e≤P)
    (hQBefore : qbase+2*e≤B) (hMBefore : mbase+2*(e+1)≤B) (hDBefore : dbase+2*e≤B)
    (q M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) (hq : q.degree<(e : WithBot ℕ))
    (s : MachineState) (hpc : s.pc=0) (hInput : Inputs e qbase mbase dbase inverse P output B s)
    (hQWords : ∀ i<e,readComplex s.memory qbase i=q.coeff i)
    (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i)
    (hDWords : ∀ i<e,readComplex s.memory dbase i=(derivative M).coeff i) :
    ∃ ticks final,execute (rowProgram radix) ticks s=some final ∧ final.pc=address radix 6 ∧
      Data radix e qbase mbase dbase inverse P output B final ∧
      (∀ i<P,readComplex final.memory (paddedBase radix e B) i=
        (reflect (e-1) ((derivative M*q)%M)).coeff i) ∧
      (∀ x,(x<B ∨ workspaceEnd radix e P B≤x) → final.memory x=s.memory x) ∧
      (∀ r,2960≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) ∧
      ticks≤NLABrentKungModularProductProgram.productClock radix e+11*e+19*P+71 := by
  let A := (derivative M*q)%M
  have hA : A.degree<(e : WithBot ℕ) := by
    simpa only [degree_eq_natDegree hM.ne_zero,hDegree] using degree_mod_lt (derivative M*q) hM.ne_zero
  let args := prepared radix 0 (initialAssignments radix) s
  have hArgsTrace : execute (rowProgram radix) ((initialAssignments radix).length+1) s=some args :=
    setup_execution radix 0 (initialAssignments radix) (by decide) rfl s
      (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
  have hArgsMemory : args.memory=s.memory := prepared_memory _ _ _ _
  have hArgsData := initial_data radix e qbase mbase dbase inverse P output B s hInput
  obtain ⟨hE,hD,hQ,hModulus,hOut,hWork,hModWork,hRev,hF,hProd,hScratch,hEnd⟩ :=
    initial_values radix {s with pc := 0}
  obtain ⟨tm,modular,hModularTrace,hModularPc,hModularWords,hModularMemory,hModularIndices,
      hModularRegisters,hModularClock⟩ :=
    modular_trace radix e qbase mbase dbase B hk he hQBefore hMBefore hDBefore q M hM hDegree hq
      args rfl (hE.trans hInput.degree) (hD.trans hInput.derivative) (hQ.trans hInput.qSource)
      (hModulus.trans hInput.modulus) (hOut.trans hInput.workspace)
      (by change (run (initialAssignments radix) {s with pc := 0}).indices 2505=_
          rw [hWork,hInput.degree,hInput.workspace])
      (by simpa only [hArgsMemory] using hDWords)
      (by simpa only [hArgsMemory] using hQWords)
      (by simpa only [hArgsMemory] using hMWords)
  have hModularData : Data radix e qbase mbase dbase inverse P output B modular :=
    hArgsData.transfer _ _ _ _ _ _ _ _ _ (fun r hr => hModularIndices r (by omega))
  let reverseArgs := prepared radix 2 reverseAssignments modular
  have hReverseArgsTrace : execute (rowProgram radix) (reverseAssignments.length+1) modular=some reverseArgs :=
    setup_execution radix 2 reverseAssignments (by decide) rfl modular hModularPc
  have hReverseArgsData : Data radix e qbase mbase dbase inverse P output B reverseArgs :=
    hModularData.prepared _ _ _ _ _ _ _ _ _ _ reverseAssignments modular (by decide)
  have hReverseArgsMemory : reverseArgs.memory=modular.memory := prepared_memory _ _ _ _
  obtain ⟨hRE,hRS,hRO⟩ := reverse_values {modular with pc := 0}
  obtain ⟨reverse,hReverseTrace,hReversePc,hReverseWords,hReverseMemory,hReverseIndices,hReverseRegisters⟩ :=
    reverse_trace radix e B he A hA reverseArgs rfl (hRE.trans hModularData.degree)
      (hRS.trans hModularData.workspace) (hRO.trans hModularData.reversed)
      (by simpa only [hReverseArgsMemory] using hModularWords)
  have hReverseData : Data radix e qbase mbase dbase inverse P output B reverse :=
    hReverseArgsData.transfer _ _ _ _ _ _ _ _ _ (fun r hr => hReverseIndices r (by omega))
  let padArgs := prepared radix 4 padAssignments reverse
  have hPadArgsTrace : execute (rowProgram radix) (padAssignments.length+1) reverse=some padArgs :=
    setup_execution radix 4 padAssignments (by decide) rfl reverse hReversePc
  have hPadArgsData : Data radix e qbase mbase dbase inverse P output B padArgs :=
    hReverseData.prepared _ _ _ _ _ _ _ _ _ _ padAssignments reverse (by decide)
  have hPadArgsMemory : padArgs.memory=reverse.memory := prepared_memory _ _ _ _
  obtain ⟨hPE,hPPrefix,hPS,hPO⟩ := pad_values {reverse with pc := 0}
  obtain ⟨tp,final,hPadTrace,hFinalPc,hFinalWords,hPadMemory,hPadIndices,hPadRegisters,hPadClock⟩ :=
    pad_trace radix e P (reversedBase radix e B) (paddedBase radix e B) hP (by unfold paddedBase;omega)
      (reflect (e-1) A) (NLANewtonDivisionAlgebra.reflect_support e A he hA) padArgs rfl
      (hPE.trans hReverseData.capacityValue) (hPPrefix.trans hReverseData.degree)
      (hPS.trans hReverseData.reversed) (hPO.trans hReverseData.padded)
      (by simpa only [hPadArgsMemory] using hReverseWords)
  have hFinalData : Data radix e qbase mbase dbase inverse P output B final :=
    hPadArgsData.transfer _ _ _ _ _ _ _ _ _ (fun r hr => hPadIndices r (by omega))
  have hLowR : B≤reversedBase radix e B :=
    (show B≤modularWorkspace e B by unfold modularWorkspace;omega).trans (modular_before_reversed radix e B)
  have hLowF : B≤paddedBase radix e B := hLowR.trans (by unfold paddedBase;omega)
  have hRFinish := reversed_before_end radix e P B
  have hFFinish : paddedBase radix e B+2*P≤workspaceEnd radix e P B := by
    unfold workspaceEnd productBase
    omega
  have hFrame (x : ℕ) (hx : x<B ∨ workspaceEnd radix e P B≤x) : final.memory x=s.memory x := by
    have hPadFrame : x<paddedBase radix e B ∨ paddedBase radix e B+2*P≤x := by
      rcases hx with h|h
      · exact Or.inl (h.trans_le hLowF)
      · exact Or.inr (hFFinish.trans h)
    have hReverseFrame : x<reversedBase radix e B ∨ reversedBase radix e B+2*e≤x := by
      rcases hx with h|h
      · exact Or.inl (h.trans_le hLowR)
      · exact Or.inr (hRFinish.trans h)
    have hModularFrame : x<B ∨ reversedBase radix e B≤x := by
      rcases hx with h|h
      · exact Or.inl h
      · exact Or.inr (by omega)
    rw [hPadMemory x hPadFrame,hPadArgsMemory,hReverseMemory x hReverseFrame,hReverseArgsMemory,
      hModularMemory x hModularFrame,hArgsMemory]
  have hTrace : execute (rowProgram radix)
      ((initialAssignments radix).length+1+tm+(reverseAssignments.length+1)+(11*e+8)+
        (padAssignments.length+1)+tp) s=some final := by
    rw [execute_add,execute_add,execute_add,execute_add,execute_add,hArgsTrace,Option.bind_some,
      hModularTrace,Option.bind_some,hReverseArgsTrace,Option.bind_some,hReverseTrace,Option.bind_some,
      hPadArgsTrace,Option.bind_some,hPadTrace]
  refine ⟨_,final,hTrace,hFinalPc,hFinalData,hFinalWords,hFrame,?_,?_,?_⟩
  · intro r hr
    exact (hPadIndices r (by omega)).trans
      ((prepared_index _ _ _ _ _ (by simp [padAssignments,destination];omega)).trans
        ((hReverseIndices r (by omega)).trans
          ((prepared_index _ _ _ _ _ (by simp [reverseAssignments,destination];omega)).trans
            ((hModularIndices r (by omega)).trans
              (prepared_index _ _ _ _ _ (by simp [initialAssignments,destination];omega))))))
  · intro r hr
    exact (hPadRegisters r (by omega)).trans
      ((congrFun (prepared_registers radix 4 padAssignments reverse) r).trans
        ((hReverseRegisters r (by omega)).trans
          ((congrFun (prepared_registers radix 2 reverseAssignments modular) r).trans
            ((hModularRegisters r hr).trans
              (congrFun (prepared_registers radix 0 (initialAssignments radix) s) r)))))
  · simp only [initialAssignments,reverseAssignments,padAssignments,List.length_cons,List.length_nil]
    omega

end NLABrentKungLaurentRowPrefixExecution
