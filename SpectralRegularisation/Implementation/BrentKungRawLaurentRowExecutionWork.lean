module

public import SpectralRegularisation.Implementation.BrentKungRawLaurentRowCallsWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawLaurentRowExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree Polynomial
  NLABrentKungRawLaurentRowProgram NLABrentKungRawLaurentRowSetup NLABrentKungRawLaurentRowCalls

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- The derivative, reciprocal table and its capacity are computed from raw M.
Only ordinary q/M coefficient words and nonoverlapping workspace are inputs. -/
theorem rawRowProgram_correct (radix e qbase mbase output B : ℕ) (hk : 2≤radix) (he : 0<e)
    (hQBefore : qbase+2*e≤B) (hMBefore : mbase+2*(e+1)≤B) (hOutputBefore : output+2*e≤B)
    (q M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) (hq : q.degree<(e : WithBot ℕ))
    (s : MachineState) (hpc : s.pc=0) (hE : s.indices 3000=e) (hQ : s.indices 3001=qbase)
    (hModulus : s.indices 3002=mbase) (hOutput : s.indices 3003=output) (hB : s.indices 3004=B)
    (hQWords : ∀ i<e,readComplex s.memory qbase i=q.coeff i)
    (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (rawRowProgram radix) ticks s=some final ∧
      Halted (rawRowProgram radix) final ∧ final.pc=address radix 6 ∧ ticks≤rawRowClock radix e ∧
      final.indices 0=e ∧ final.indices 16=output ∧ final.indices 17=workspaceEnd radix e B ∧
      (∀ i<e,readComplex final.memory output i=
        (NLABrentKungLaurentAlgebra.laurentRow e ((M.derivative*q)%M) M).coeff i) ∧
      (∀ x,(x<output ∨ output+2*e≤x) → (x<B ∨ workspaceEnd radix e B≤x) → final.memory x=s.memory x) ∧
      (∀ r,3060≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  let P := NLABrentKungLaurentPreparationProgram.capacity e
  let G := NLABrentKungLaurentPreparationProgram.inverseBase e B
  let D := derivativeBase radix e B
  let B1 := localWorkspace radix e B
  obtain ⟨hBD,hDB1,hB1End⟩ := workspace_bounds radix e B
  have hGBefore : G+2*P≤D := by
    calc
      G+2*P=NLABrentKungLaurentPreparationProgram.reciprocalBase e B+4*P := by
        dsimp [G,P,NLABrentKungLaurentPreparationProgram.inverseBase]
        ring
      _≤NLABrentKungLaurentPreparationProgram.reciprocalBase e B+(10+67*radix)*P :=
        Nat.add_le_add_left (Nat.mul_le_mul_right P (by omega)) _
      _=D := rfl
  let initial := prepared radix 0 1 initialAssignments s
  have hInitialTrace : execute (rawRowProgram radix) (initialAssignments.length+1) s=some initial :=
    setup_execution radix 0 1 initialAssignments (by decide) rfl s (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
  have hInitialMemory : initial.memory=s.memory := prepared_memory _ _ _ _ _
  have hInitialRaw (r : ℕ) (hr : 3000≤r) : initial.indices r=s.indices r := by
    apply prepared_index
    simp [initialAssignments,destination]
    omega
  obtain ⟨hIE,hIM,hIB⟩ := initial_values {s with pc := 0}
  obtain ⟨tp,prepped,hPrepTrace,hPrepPc,hP,hG,hD,hGWords,hPrepMemory,hPrepIndices,hPrepRegisters,hPrepClock⟩ :=
    preparation_trace radix e mbase B hk hMBefore M hM hDegree initial rfl
      (hIE.trans hE) (hIM.trans hModulus) (hIB.trans hB)
      (by simpa only [hInitialMemory] using hMWords)
  have hPrepRaw (r : ℕ) (hr : 3000≤r) : prepped.indices r=s.indices r :=
    (hPrepIndices r (by omega)).trans (hInitialRaw r hr)
  let derivativeArgs := prepared radix 2 3 derivativeAssignments prepped
  have hDerivativeArgsTrace : execute (rawRowProgram radix) (derivativeAssignments.length+1) prepped=some derivativeArgs :=
    setup_execution radix 2 3 derivativeAssignments (by decide) rfl prepped hPrepPc
  have hDerivativeArgsMemory : derivativeArgs.memory=prepped.memory := prepared_memory _ _ _ _ _
  obtain ⟨hCP,hCG,hCD,hCB,hCount,hSource,hDestination⟩ := derivative_values {prepped with pc := 0}
  have hCacheP : derivativeArgs.indices 3020=P := hCP.trans hP
  have hCacheG : derivativeArgs.indices 3021=G := hCG.trans hG
  have hCacheD : derivativeArgs.indices 3022=D := hCD.trans hD
  have hCacheB : derivativeArgs.indices 3024=B1 := by
    change (run derivativeAssignments {prepped with pc := 0}).indices 3024=_
    rw [hCB,hD,hPrepRaw 3000 (by decide),hE]
    rfl
  have hArgsRaw (r : ℕ) (hr : 3000≤r) (hHi : r≤3004) : derivativeArgs.indices r=s.indices r := by
    exact (prepared_index _ _ _ _ _ _ (by simp [derivativeAssignments,destination];omega)).trans (hPrepRaw r hr)
  have hMWordsArgs (i : ℕ) (hi : i<e+1) : readComplex derivativeArgs.memory mbase i=M.coeff i := by
    rw [hDerivativeArgsMemory,NLAPolynomialPadCopy.readComplex_congr mbase i
      (hPrepMemory _ (Or.inl (by omega))) (hPrepMemory _ (Or.inl (by omega))),hInitialMemory]
    exact hMWords i hi
  obtain ⟨td,derived,hDerivativeTrace,hDerivedPc,hDWords,hDerivativeMemory,hDerivativeIndices,hDerivativeRegisters,hDerivativeClock⟩ :=
    derivative_trace radix e mbase D (hMBefore.trans hBD) M hM hDegree derivativeArgs rfl
      (hCount.trans (congrArg (·+1) ((hPrepRaw 3000 (by decide)).trans hE)))
      (hSource.trans ((hPrepRaw 3002 (by decide)).trans hModulus)) (hDestination.trans hD) hMWordsArgs
  let rowArgs := prepared radix 4 5 rowAssignments derived
  have hRowArgsTrace : execute (rawRowProgram radix) (rowAssignments.length+1) derived=some rowArgs :=
    setup_execution radix 4 5 rowAssignments (by decide) rfl derived hDerivedPc
  have hRowArgsMemory : rowArgs.memory=derived.memory := prepared_memory _ _ _ _ _
  have hDerivedRaw (r : ℕ) (hr : 3000≤r) (hHi : r≤3004) : derived.indices r=s.indices r :=
    (hDerivativeIndices r (by omega)).trans (hArgsRaw r hr hHi)
  obtain ⟨hRE,hRQ,hRM,hRD,hRG,hRP,hRO,hRB⟩ := row_values {derived with pc := 0}
  have hInput : NLABrentKungLaurentRowData.Inputs e qbase mbase D G P output B1 rowArgs :=
    ⟨hRE.trans ((hDerivedRaw 3000 (by decide) (by decide)).trans hE),
      hRQ.trans ((hDerivedRaw 3001 (by decide) (by decide)).trans hQ),
      hRM.trans ((hDerivedRaw 3002 (by decide) (by decide)).trans hModulus),
      hRD.trans ((hDerivativeIndices 3022 (by decide)).trans hCacheD),
      hRG.trans ((hDerivativeIndices 3021 (by decide)).trans hCacheG),
      hRP.trans ((hDerivativeIndices 3020 (by decide)).trans hCacheP),
      hRO.trans ((hDerivedRaw 3003 (by decide) (by decide)).trans hOutput),
      hRB.trans ((hDerivativeIndices 3024 (by decide)).trans hCacheB)⟩
  have hQReady (i : ℕ) (hi : i<e) : readComplex rowArgs.memory qbase i=q.coeff i := by
    rw [hRowArgsMemory,NLAPolynomialPadCopy.readComplex_congr qbase i
      (hDerivativeMemory _ (Or.inl (by omega))) (hDerivativeMemory _ (Or.inl (by omega))),hDerivativeArgsMemory,
      NLAPolynomialPadCopy.readComplex_congr qbase i
      (hPrepMemory _ (Or.inl (by omega))) (hPrepMemory _ (Or.inl (by omega))),hInitialMemory]
    exact hQWords i hi
  have hMReady (i : ℕ) (hi : i<e+1) : readComplex rowArgs.memory mbase i=M.coeff i := by
    rw [hRowArgsMemory,NLAPolynomialPadCopy.readComplex_congr mbase i
      (hDerivativeMemory _ (Or.inl (by omega))) (hDerivativeMemory _ (Or.inl (by omega)))]
    exact hMWordsArgs i hi
  have hGReady (i : ℕ) (hi : i<P) : readComplex rowArgs.memory G i=
      (NLABrentKungLaurentRowData.inversePolynomial e M).coeff i := by
    rw [hRowArgsMemory,NLAPolynomialPadCopy.readComplex_congr G i
      (hDerivativeMemory _ (Or.inl (by omega))) (hDerivativeMemory _ (Or.inl (by omega))),hDerivativeArgsMemory]
    exact hGWords i hi
  obtain ⟨tr,final,hRowTrace,hFinalPc,hRowClock,hCountFinal,hBaseFinal,hEndFinal,hWords,hRowMemory,hRowIndices,hRowRegisters⟩ :=
    row_trace radix e qbase mbase D G P output B1 hk he rfl (hQBefore.trans (hBD.trans hDB1))
      (hMBefore.trans (hBD.trans hDB1)) le_rfl (hGBefore.trans hDB1)
      (hOutputBefore.trans (hBD.trans hDB1)) q M hM hDegree hq rowArgs rfl hInput hQReady hMReady
      (by simpa only [hRowArgsMemory] using hDWords) hGReady
  have hTrace : execute (rawRowProgram radix)
      (initialAssignments.length+1+tp+(derivativeAssignments.length+1)+td+(rowAssignments.length+1)+tr) s=some final := by
    rw [execute_add,execute_add,execute_add,execute_add,execute_add,hInitialTrace,Option.bind_some,hPrepTrace,
      Option.bind_some,hDerivativeArgsTrace,Option.bind_some,hDerivativeTrace,Option.bind_some,hRowArgsTrace,
      Option.bind_some,hRowTrace]
  refine ⟨_,final,hTrace,root_halted radix final hFinalPc,hFinalPc,?_,hCountFinal,hBaseFinal,hEndFinal,hWords,?_,?_,?_⟩
  · unfold rawRowClock
    dsimp only [P] at hRowClock
    simp only [initialAssignments,derivativeAssignments,rowAssignments,List.length_cons,List.length_nil]
    omega
  · intro x hx hw
    have hRowOut : x<B1 ∨ workspaceEnd radix e B≤x := by rcases hw with h|h;exact Or.inl (h.trans_le (hBD.trans hDB1));exact Or.inr h
    have hDOut : x<D ∨ D+2*e≤x := by rcases hw with h|h;exact Or.inl (h.trans_le hBD);exact Or.inr (hB1End.trans h)
    have hPrepOut : x<B ∨ D≤x := by rcases hw with h|h;exact Or.inl h;exact Or.inr (hDB1.trans (hB1End.trans h))
    rw [hRowMemory x hx hRowOut,hRowArgsMemory,hDerivativeMemory x hDOut,
      hDerivativeArgsMemory,hPrepMemory x hPrepOut,hInitialMemory]
  · intro r hr
    exact (hRowIndices r (by omega)).trans
      ((prepared_index _ _ _ _ _ _ (by simp [rowAssignments,destination];omega)).trans
        ((hDerivativeIndices r (by omega)).trans
          ((prepared_index _ _ _ _ _ _ (by simp [derivativeAssignments,destination];omega)).trans
            ((hPrepIndices r (by omega)).trans (hInitialRaw r (by omega))))))
  · intro r hr
    exact (hRowRegisters r hr).trans
      ((congrFun (prepared_registers radix 4 5 rowAssignments derived) r).trans
        ((hDerivativeRegisters r (by omega)).trans
          ((congrFun (prepared_registers radix 2 3 derivativeAssignments prepped) r).trans
            ((hPrepRegisters r hr).trans (congrFun (prepared_registers radix 0 1 initialAssignments s) r)))))

end NLABrentKungRawLaurentRowExecution
