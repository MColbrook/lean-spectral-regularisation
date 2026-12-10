module

public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesPowerPrefixWork
public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesFinishWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerFamiliesExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABrentKungPowerFamiliesProgram NLABrentKungPowerFamiliesGeometry NLABrentKungPowerFamiliesMemory

/-- ONE fixed program derives strict capacity, both modular-power families,
the ordinary baby transpose and all Laurent rows from raw polynomial words.
All initialization, table preparation, guards, calls and returns are charged. -/
theorem familiesProgram_correct (radix e source mbase B : ℕ) (hRadix : 2≤radix) (he : 0<e)
    (hSource : source+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
    (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (hp : p.degree<(e : WithBot ℕ)) (initial : MachineState) (hpc : initial.pc=0)
    (hE : initial.indices 10000=e) (hSourceInput : initial.indices 10001=source)
    (hMInput : initial.indices 10002=mbase) (hBInput : initial.indices 10003=B)
    (hPWords : ∀ i<e,readComplex initial.memory source i=p.coeff i)
    (hMWords : ∀ i<e+1,readComplex initial.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (familiesProgram radix) ticks initial=some final ∧
      Halted (familiesProgram radix) final ∧ final.pc=address radix 11 ∧ ticks≤familiesClock radix e ∧
      e<side e*side e ∧ side e*side e≤4*max 1 e ∧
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
      (∀ i<e,readComplex final.memory source i=p.coeff i) ∧
      (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
      (∀ x,x<B ∨ workspaceEnd radix e B≤x → final.memory x=initial.memory x) ∧
      (∀ r,10052≤r → final.indices r=initial.indices r) ∧
      (∀ r,32≤r → final.registers r=initial.registers r) := by
  obtain ⟨tp,ready,hPrefix,hReadyPc,hPrefixClock,hCache,hStrict,hUpper,hBaby,hGiant,hPReady,hMReady,
      hPrefixMemory,hPrefixIndices,hPrefixReals⟩ :=
    NLABrentKungPowerFamiliesPowerPrefix.power_prefix_correct radix e source mbase B hRadix he
      hSource hModulus p M hM hDegree hp initial hpc hE hSourceInput hMInput hBInput hPWords hMWords
  obtain ⟨ts,final,hSuffix,hHalt,hPc,hSuffixClock,hN,hK,hBabyBase,hTransposeBase,hLaurentBase,
      hWork,hEnd,hTranspose,hLaurent,hSuffixMemory,hSuffixIndices,hSuffixReals⟩ :=
    NLABrentKungPowerFamiliesFinish.tables_suffix_correct radix e source mbase B hRadix he hModulus
      p M hM hDegree ready hReadyPc hCache (by intro a ha;exact hBaby a (by omega)) hGiant hMReady
  have hFull : execute (familiesProgram radix) (tp+ts) initial=some final := by
    rw [execute_add,hPrefix,Option.bind_some,hSuffix]
  obtain ⟨hBG,hGT,hTL,hLW⟩ := base_chain e B
  refine ⟨tp+ts,final,hFull,hHalt,hPc,?_,hStrict,hUpper,hN,hK,hBabyBase,hTransposeBase,hLaurentBase,
    hWork,hEnd,hTranspose,hLaurent,?_,?_,?_,?_,?_⟩
  · unfold familiesClock
    omega
  · intro i hi
    rw [readComplex_before source e (transposeBase e B) i (by omega) hi
      (by intro x hx;exact hSuffixMemory x (Or.inl hx))]
    exact hPReady i hi
  · intro i hi
    rw [readComplex_before mbase (e+1) (transposeBase e B) i (by omega) hi
      (by intro x hx;exact hSuffixMemory x (Or.inl hx))]
    exact hMReady i hi
  · intro x hx
    exact (hSuffixMemory x (hx.imp (by intro h;omega) id)).trans (hPrefixMemory x hx)
  · intro r hr;exact (hSuffixIndices r hr).trans (hPrefixIndices r hr)
  · intro r hr;exact (hSuffixReals r hr).trans (hPrefixReals r hr)

end NLABrentKungPowerFamiliesExecution
