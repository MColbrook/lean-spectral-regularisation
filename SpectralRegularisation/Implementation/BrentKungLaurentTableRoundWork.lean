module

public import SpectralRegularisation.Implementation.BrentKungLaurentTableCacheWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentTableRound
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree Polynomial
  NLABrentKungLaurentTableProgram NLABrentKungLaurentTableSetup NLABrentKungLaurentTableData
  NLABrentKungLaurentTableCache NLABrentKungLaurentTableCalls

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem round (radix e rows source mbase output B j : ℕ) (hk : 2≤radix) (he : 0<e) (hj : j<rows)
    (hSource : source+tableWords e rows≤B) (hModulus : mbase+2*(e+1)≤B)
    (hOutput : output+tableWords e rows≤B)
    (hSourceSep : source+tableWords e rows≤output ∨ output+tableWords e rows≤source)
    (hModulusSep : mbase+2*(e+1)≤output ∨ output+tableWords e rows≤mbase)
    (q : ℕ → Polynomial ℂ) (M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (hq : ∀ r<rows,(q r).degree<(e : WithBot ℕ)) (original s : MachineState)
    (hpc : s.pc=address radix 1) (hInv : Invariant radix e rows source mbase output B q M original j s) :
    ∃ ticks final,execute (rowTableProgram radix) ticks s=some final ∧ final.pc=address radix 1 ∧
      Invariant radix e rows source mbase output B q M original (j+1) final ∧
      ticks≤NLABrentKungRawLaurentRowProgram.rawRowClock radix e+14 := by
  let guarded := guardState radix s
  have hGuard : execute (rowTableProgram radix) 1 s=some guarded := guard_execute radix s hpc
  have hGuardPc : guarded.pc=address radix 2 := by simp [guarded,guardState,hInv.counter,hInv.rowCount,hj]
  have hCacheGuard : Cache radix e rows source mbase output B j guarded :=
    hInv.toCache.transfer radix e rows source mbase output B j (fun _ _ => rfl)
  let args := prepared radix 2 3 rowAssignments guarded
  have hArgsTrace : execute (rowTableProgram radix) (rowAssignments.length+1) guarded=some args :=
    setup_execution radix 2 3 rowAssignments (by decide) rfl guarded hGuardPc
  have hArgsMemory : args.memory=s.memory := prepared_memory _ _ _ _ _
  have hCacheArgs : Cache radix e rows source mbase output B j args :=
    prepared_cache radix 2 3 e rows source mbase output B j rowAssignments guarded hCacheGuard (by decide)
  obtain ⟨hE,hQ,hMArg,hO,hB⟩ := row_values {guarded with pc := 0}
  have hSourceSpan := row_span_in_table e rows source j hj
  have hOutputSpan := row_span_in_table e rows output j hj
  obtain ⟨tr,computed,hRowTrace,hComputedPc,hRowClock,hRowWords,hRowMemory,hRowIndices,hRowRegisters⟩ :=
    raw_row_trace radix e (rowBase e source j) mbase (rowBase e output j) B hk he
      (hSourceSpan.trans hSource) hModulus (hOutputSpan.trans hOutput) (q j) M hM hDegree (hq j hj)
      args rfl (hE.trans hInv.degree) (hQ.trans hInv.currentSource) (hMArg.trans hInv.modulus)
      (hO.trans hInv.currentOutput) (hB.trans hInv.workspace)
      (by simpa only [hArgsMemory] using hInv.sourceWords j hj)
      (by simpa only [hArgsMemory] using hInv.modulusWords)
  have hCacheComputed : Cache radix e rows source mbase output B j computed := hCacheArgs.transfer _ _ _ _ _ _ _ _ hRowIndices
  let final := prepared radix 4 1 advanceAssignments computed
  have hAdvanceTrace : execute (rowTableProgram radix) (advanceAssignments.length+1) computed=some final :=
    setup_execution radix 4 1 advanceAssignments (by decide) rfl computed hComputedPc
  have hFinalMemory : final.memory=computed.memory := prepared_memory _ _ _ _ _
  have hLocalFrame (x : ℕ) (hx : x<rowBase e output j ∨ rowBase e output j+2*e≤x)
      (hw : x<B ∨ NLABrentKungRawLaurentRowArena.arenaEnd radix e B≤x) : final.memory x=s.memory x := by
    rw [hFinalMemory,hRowMemory x hx hw,hArgsMemory]
  have hOutputStart : output≤rowBase e output j := Nat.le_add_right _ _
  have hOutsideRow (x : ℕ) (hx : x<output ∨ output+tableWords e rows≤x) :
      x<rowBase e output j ∨ rowBase e output j+2*e≤x := by
    rcases hx with h|h
    · exact Or.inl (h.trans_le hOutputStart)
    · exact Or.inr (hOutputSpan.trans h)
  have hSourcesFrame (r i : ℕ) (hr : r<rows) (hi : i<e) :
      readComplex final.memory (rowBase e source r) i=readComplex s.memory (rowBase e source r) i := by
    obtain ⟨hLo,hHi⟩ := row_word_in_table e rows source r i hr hi
    have hOutside (x : ℕ) (hL : source≤x) (hH : x<source+tableWords e rows) :
        x<output ∨ output+tableWords e rows≤x := by
      rcases hSourceSep with h|h
      · exact Or.inl (hH.trans_le h)
      · exact Or.inr (h.trans hL)
    exact NLAPolynomialPadCopy.readComplex_congr _ _
      (hLocalFrame _ (hOutsideRow _ (hOutside _ hLo (by omega))) (Or.inl (by omega)))
      (hLocalFrame _ (hOutsideRow _ (hOutside _ (by omega) hHi)) (Or.inl (by omega)))
  have hModulusFrame (i : ℕ) (hi : i<e+1) : readComplex final.memory mbase i=readComplex s.memory mbase i := by
    have hOutside (x : ℕ) (hL : mbase≤x) (hH : x<mbase+2*(e+1)) :
        x<output ∨ output+tableWords e rows≤x := by
      rcases hModulusSep with h|h
      · exact Or.inl (hH.trans_le h)
      · exact Or.inr (h.trans hL)
    exact NLAPolynomialPadCopy.readComplex_congr _ _
      (hLocalFrame _ (hOutsideRow _ (hOutside _ (by omega) (by omega))) (Or.inl (by omega)))
      (hLocalFrame _ (hOutsideRow _ (hOutside _ (by omega) (by omega))) (Or.inl (by omega)))
  have hFinalInvariant : Invariant radix e rows source mbase output B q M original (j+1) final := by
    refine ⟨advance_cache radix e rows source mbase output B j computed hCacheComputed,?_,?_,?_,?_,?_,?_⟩
    · intro r hr i hi
      rw [hSourcesFrame r i hr hi]
      exact hInv.sourceWords r hr i hi
    · intro i hi
      rw [hModulusFrame i hi]
      exact hInv.modulusWords i hi
    · intro r hr i hi
      by_cases hOld : r<j
      · have hOldSpan := row_span_le e output r j hOld
        have hOldEnd := row_span_in_table e rows output r (by omega)
        rw [NLAPolynomialPadCopy.readComplex_congr (rowBase e output r) i
          (hLocalFrame _ (Or.inl (by omega)) (Or.inl (by omega)))
          (hLocalFrame _ (Or.inl (by omega)) (Or.inl (by omega)))]
        exact hInv.rowsCorrect r hOld i hi
      · have hR : r=j := by omega
        subst r
        rw [hFinalMemory]
        exact hRowWords i hi
    · intro x hx hw
      exact (hLocalFrame x (hOutsideRow x hx) hw).trans (hInv.memoryFrame x hx hw)
    · intro r hr
      exact (prepared_index _ _ _ _ _ _ (by simp [advanceAssignments,destination];omega)).trans
        ((hRowIndices r (by omega)).trans
          ((prepared_index _ _ _ _ _ _ (by simp [rowAssignments,destination];omega)).trans (hInv.indexFrame r hr)))
    · intro r hr
      exact (congrFun (prepared_registers radix 4 1 advanceAssignments computed) r).trans
        ((hRowRegisters r hr).trans ((congrFun (prepared_registers radix 2 3 rowAssignments guarded) r).trans (hInv.realFrame r hr)))
  refine ⟨1+(rowAssignments.length+1)+tr+(advanceAssignments.length+1),final,?_,rfl,hFinalInvariant,?_⟩
  · rw [execute_add,execute_add,execute_add,hGuard,Option.bind_some,hArgsTrace,
      Option.bind_some,hRowTrace,Option.bind_some,hAdvanceTrace]
  · simp only [rowAssignments,advanceAssignments,List.length_cons,List.length_nil]
    omega

end NLABrentKungLaurentTableRound
