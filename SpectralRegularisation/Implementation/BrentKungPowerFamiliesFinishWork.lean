module

public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesTransposeCallWork
public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesLaurentCallWork
public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesReturnWork
public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesMemoryWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerFamiliesFinish
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLABrentKungPowerFamiliesProgram NLABrentKungPowerFamiliesSetup NLABrentKungPowerFamiliesLayout
  NLABrentKungPowerFamiliesArguments NLABrentKungPowerFamiliesGeometry NLABrentKungPowerFamiliesMemory

theorem tables_suffix_correct (radix e source mbase B : ℕ) (hRadix : 2≤radix) (he : 0<e)
    (hModulus : mbase+2*(e+1)≤B) (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (s : MachineState) (hpc : s.pc=address radix 6) (hCache : CacheValues e source mbase B s)
    (hBaby : ∀ a<side e,∀ i<e,readComplex s.memory
      (NLABrentKungPowerTableData.rowBase e (babyBase e B) a) i=
      (NLABrentKungPowerTableAlgebra.powerResidue M p a).coeff i)
    (hGiant : ∀ j<side e,∀ i<e,readComplex s.memory
      (NLABrentKungLaurentTableData.rowBase e (giantBase e B) j) i=
      (NLABrentKungPowerTableAlgebra.powerResidue M
        (NLABrentKungPowerTableAlgebra.powerResidue M p (side e)) j).coeff i)
    (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (familiesProgram radix) ticks s=some final ∧
      Halted (familiesProgram radix) final ∧ final.pc=address radix 11 ∧
      ticks≤NLAOrdinaryRectangularTransposeProgram.transposeClock (side e) e+
        NLABrentKungLaurentTableProgram.tableClock radix e (side e)+26 ∧
      final.indices 0=e ∧ final.indices 1=side e ∧ final.indices 15=babyBase e B ∧
      final.indices 16=transposeBase e B ∧ final.indices 17=laurentBase e B ∧
      final.indices 18=workBase e B ∧ final.indices 19=workspaceEnd radix e B ∧
      (∀ i<e,∀ a<side e,readComplex final.memory (transposeBase e B) ((side e)*i+a)=
        (NLABrentKungPowerTableAlgebra.powerResidue M p a).coeff i) ∧
      (∀ j<side e,∀ i<e,readComplex final.memory
        (NLABrentKungLaurentTableData.rowBase e (laurentBase e B) j) i=
        (NLABrentKungLaurentTableData.rowPolynomial e
          (NLABrentKungPowerTableAlgebra.powerResidue M
            (NLABrentKungPowerTableAlgebra.powerResidue M p (side e)) j) M).coeff i) ∧
      (∀ x,x<transposeBase e B ∨ workspaceEnd radix e B≤x → final.memory x=s.memory x) ∧
      (∀ r,10052≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  obtain ⟨hBG,hGT,hTL,hLW⟩ := base_chain e B
  have hBW := workBase_ge e B
  let ta := prepared radix 6 7 transposeAssignments s
  have hTA : execute (familiesProgram radix) 6 s=some ta :=
    setup_execution radix 6 7 transposeAssignments (by decide) rfl s hpc
  have hTAMemory : ta.memory=s.memory := prepared_memory _ _ _ _ _
  have hTACache : CacheValues e source mbase B ta := prepared_cache radix 6 7 e source mbase B
    transposeAssignments s hCache (by intro r hr hu;simp [transposeAssignments,destination];omega)
  obtain ⟨hTRows,hTCols,hTSource,hTOutput⟩ := transpose_values radix e source mbase B s hCache
  obtain ⟨tt,trans,hTransRun,hTransPc,hTransClock,hTransCache,hTransWords,hTransMemory,hTransIndices,hTransReals⟩ :=
    NLABrentKungPowerFamiliesTransposeCall.transpose_call_correct radix e source mbase B p M ta rfl
      hTACache ⟨hTRows,hTCols,hTSource,hTOutput⟩ (by simpa only [hTAMemory] using hBaby)
  let la := prepared radix 8 9 laurentAssignments trans
  have hLA : execute (familiesProgram radix) 8 trans=some la :=
    setup_execution radix 8 9 laurentAssignments (by decide) rfl trans hTransPc
  have hLAMemory : la.memory=trans.memory := prepared_memory _ _ _ _ _
  have hLACache : CacheValues e source mbase B la := prepared_cache radix 8 9 e source mbase B
    laurentAssignments trans hTransCache (by intro r hr hu;simp [laurentAssignments,destination];omega)
  have hML : ∀ i<e+1,readComplex la.memory mbase i=M.coeff i := by
    intro i hi
    rw [hLAMemory,readComplex_before mbase (e+1) (transposeBase e B) i (by omega) hi
      (by intro x hx;exact hTransMemory x (Or.inl hx)),hTAMemory]
    exact hMWords i hi
  have hGL : ∀ j<side e,∀ i<e,readComplex la.memory
      (NLABrentKungLaurentTableData.rowBase e (giantBase e B) j) i=
      (NLABrentKungPowerTableAlgebra.powerResidue M
        (NLABrentKungPowerTableAlgebra.powerResidue M p (side e)) j).coeff i := by
    intro j hj i hi
    have hRow := NLABrentKungLaurentTableData.row_span_in_table e (side e) (giantBase e B) j hj
    change NLABrentKungLaurentTableData.rowBase e (giantBase e B) j+2*e≤transposeBase e B at hRow
    rw [hLAMemory,readComplex_before _ e (transposeBase e B) i hRow hi
      (by intro x hx;exact hTransMemory x (Or.inl hx)),hTAMemory]
    exact hGiant j hj i hi
  obtain ⟨tl,laur,hLaurRun,hLaurPc,hLaurClock,hLaurEnd,hLaurCache,hLaurWords,hModulusWords,
      hLaurMemory,hLaurIndices,hLaurReals⟩ :=
    NLABrentKungPowerFamiliesLaurentCall.laurent_call_correct radix e source mbase B hRadix he hModulus
      p M hM hDegree la rfl hLACache (laurent_values radix e source mbase B trans hTransCache) hGL hML
  let final := prepared radix 10 11 returnAssignments laur
  have hReturn : execute (familiesProgram radix) 10 laur=some final :=
    setup_execution radix 10 11 returnAssignments (by decide) rfl laur hLaurPc
  have hFinalMemory : final.memory=laur.memory := prepared_memory _ _ _ _ _
  obtain ⟨hN,hK,hBabyBase,hTransposeBase,hLaurentBase,hWork,hEnd⟩ :=
    NLABrentKungPowerFamiliesReturn.return_values radix e source mbase B laur hLaurCache hLaurEnd
  have hFull : execute (familiesProgram radix) (6+tt+8+tl+10) s=some final := by
    rw [execute_add,execute_add,execute_add,execute_add,hTA,Option.bind_some,hTransRun,Option.bind_some,
      hLA,Option.bind_some,hLaurRun,Option.bind_some,hReturn]
  refine ⟨_,final,hFull,root_halted radix final rfl,rfl,by omega,hN,hK,hBabyBase,hTransposeBase,hLaurentBase,
    hWork,hEnd,?_,?_,?_,?_,?_⟩
  · intro i hi a ha
    have hProduct := Nat.mul_le_mul_left (side e) (Nat.succ_le_iff.mpr hi)
    have hIndex : side e*i+a<side e*e := by nlinarith
    have hRowEnd : transposeBase e B+2*(side e*e)=laurentBase e B := by
      simpa only [Nat.mul_assoc] using transpose_end e B
    rw [hFinalMemory,readComplex_before (transposeBase e B) (side e*e) (laurentBase e B)
      (side e*i+a) hRowEnd.le hIndex (by intro x hx;exact hLaurMemory x (Or.inl hx)),hLAMemory]
    exact hTransWords i hi a ha
  · simpa only [hFinalMemory] using hLaurWords
  · intro x hx
    have hLM := hLaurMemory x (hx.imp (by intro h;omega) id)
    have hTM := hTransMemory x (hx.imp id (by intro h;have := workspaceEnd_ge radix e B;omega))
    exact (congrFun hFinalMemory x).trans (hLM.trans ((congrFun hLAMemory x).trans
      (hTM.trans (congrFun hTAMemory x))))
  · intro r hr
    exact (prepared_index radix 10 11 r returnAssignments laur (by simp [returnAssignments,destination];omega)).trans
      ((hLaurIndices r (by omega)).trans
        ((prepared_index radix 8 9 r laurentAssignments trans (by simp [laurentAssignments,destination];omega)).trans
          ((hTransIndices r (by omega)).trans
            (prepared_index radix 6 7 r transposeAssignments s (by simp [transposeAssignments,destination];omega)))))
  · intro r hr
    exact (congrFun (prepared_registers radix 10 11 returnAssignments laur) r).trans
      ((hLaurReals r hr).trans ((congrFun (prepared_registers radix 8 9 laurentAssignments trans) r).trans
        ((hTransReals r (by omega)).trans (congrFun (prepared_registers radix 6 7 transposeAssignments s) r))))

end NLABrentKungPowerFamiliesFinish
