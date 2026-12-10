module

public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesArgumentsWork
public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesGeometryWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerFamiliesLaurentCall
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABrentKungPowerFamiliesProgram NLABrentKungPowerFamiliesLayout NLABrentKungPowerFamiliesGeometry

theorem laurent_call_correct (radix e source mbase B : ℕ) (hRadix : 2≤radix) (he : 0<e)
    (hModulus : mbase+2*(e+1)≤B) (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (s : MachineState) (hpc : s.pc=address radix 9) (hCache : CacheValues e source mbase B s)
    (hInput : NLABrentKungLaurentTableData.Inputs e (side e) (giantBase e B) mbase
      (laurentBase e B) (workBase e B) s)
    (hGiant : ∀ j<side e,∀ i<e,readComplex s.memory
      (NLABrentKungLaurentTableData.rowBase e (giantBase e B) j) i=
      (NLABrentKungPowerTableAlgebra.powerResidue M
        (NLABrentKungPowerTableAlgebra.powerResidue M p (side e)) j).coeff i)
    (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (familiesProgram radix) ticks s=some final ∧
      final.pc=address radix 10 ∧ ticks≤NLABrentKungLaurentTableProgram.tableClock radix e (side e)+1 ∧
      final.indices 17=workspaceEnd radix e B ∧ CacheValues e source mbase B final ∧
      (∀ j<side e,∀ i<e,readComplex final.memory
        (NLABrentKungLaurentTableData.rowBase e (laurentBase e B) j) i=
        (NLABrentKungLaurentTableData.rowPolynomial e
          (NLABrentKungPowerTableAlgebra.powerResidue M
            (NLABrentKungPowerTableAlgebra.powerResidue M p (side e)) j) M).coeff i) ∧
      (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
      (∀ x,x<laurentBase e B ∨ workspaceEnd radix e B≤x → final.memory x=s.memory x) ∧
      (∀ r,3160≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  obtain ⟨hBG,hGT,hTL,hLW⟩ := base_chain e B
  have hBW := workBase_ge e B
  have hSourceEnd : giantBase e B+NLABrentKungLaurentTableProgram.tableWords e (side e)=transposeBase e B := rfl
  obtain ⟨t,result,hRun,hHalt,hPc,hClock,hN,hRows,hBase,hEnd,hWords,hSourceWords,hModulusWords,
      hMemory,hIndices,hReals⟩ :=
    NLABrentKungLaurentTableExecution.rowTableProgram_correct radix e (side e) (giantBase e B) mbase
      (laurentBase e B) (workBase e B) hRadix he (by rw [hSourceEnd];omega) (by omega)
      (by rw [laurent_end]) (Or.inl (by rw [hSourceEnd];omega)) (Or.inl (by omega))
      (fun j=>NLABrentKungPowerTableAlgebra.powerResidue M
        (NLABrentKungPowerTableAlgebra.powerResidue M p (side e)) j) M hM hDegree
      (by intro j hj;exact NLABrentKungPowerTableAlgebra.powerResidue_support e j M _ hM hDegree)
      {s with pc:=0} rfl
      ⟨hInput.degree,hInput.rowCount,hInput.sourceBase,hInput.modulus,hInput.outputBase,hInput.workspace⟩
      hGiant hMWords
  let final := callResult radix 9 10 result
  have hFull : execute (familiesProgram radix) (t+1) s=some final :=
    execute_call radix 9 10 (NLABrentKungLaurentTableProgram.rowTableProgram radix)
      (by decide) rfl s result hpc t hRun hHalt
  refine ⟨t+1,final,hFull,rfl,by omega,hEnd,?_,hWords,hModulusWords,?_,hIndices,hReals⟩
  · exact hCache.transfer e source mbase B (by intro r hr hUpper;exact hIndices r (by omega))
  · intro x hx
    apply hMemory x
    · rcases hx with hx|hx
      · exact Or.inl hx
      · exact Or.inr (by rw [laurent_end];have := workspaceEnd_ge radix e B;omega)
    · exact hx.imp (by intro h;omega) id

end NLABrentKungPowerFamiliesLaurentCall
