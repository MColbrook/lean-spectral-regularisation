module

public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesBabyCallWork
public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesArgumentsWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerFamiliesGiantCall
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABrentKungPowerFamiliesProgram NLABrentKungPowerFamiliesLayout NLABrentKungPowerFamiliesGeometry

/-- The giant call reads the stored final baby residue. Its writes start after
the complete baby table, so that table remains available to the transpose. -/
theorem giant_call_correct (radix e source mbase B : ℕ) (hRadix : 2≤radix) (he : 0<e)
    (hModulus : mbase+2*(e+1)≤B) (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (s : MachineState) (hpc : s.pc=address radix 5) (hCache : CacheValues e source mbase B s)
    (hInput : NLABrentKungPowerTableData.Inputs e (side e-1) (giantGeneratorBase e B) mbase
      (giantBase e B) (workBase e B) s)
    (hGeneratorWords : ∀ i<e,readComplex s.memory (giantGeneratorBase e B) i=
      (NLABrentKungPowerTableAlgebra.powerResidue M p (side e)).coeff i)
    (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (familiesProgram radix) ticks s=some final ∧
      final.pc=address radix 6 ∧ ticks≤NLABrentKungPowerTableProgram.tableClock radix e (side e-1)+1 ∧
      CacheValues e source mbase B final ∧
      (∀ r<side e,∀ i<e,readComplex final.memory
        (NLABrentKungPowerTableData.rowBase e (giantBase e B) r) i=
        (NLABrentKungPowerTableAlgebra.powerResidue M
          (NLABrentKungPowerTableAlgebra.powerResidue M p (side e)) r).coeff i) ∧
      (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
      (∀ x,x<giantBase e B ∨ workspaceEnd radix e B≤x → final.memory x=s.memory x) ∧
      (∀ r,2760≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  obtain ⟨hBG,hGT,hTL,hLW⟩ := base_chain e B
  have hBW := workBase_ge e B
  have hGenerator := generator_span_in_baby e B
  have hSide : side e-1+1=side e := Nat.sub_add_cancel (by have := side_positive e;omega)
  obtain ⟨t,result,hRun,hHalt,hPc,hClock,hN,hRows,hBase,hLast,hEnd,hWords,hSourceWords,hModulusWords,
      hMemory,hIndices,hReals⟩ :=
    NLABrentKungPowerTableExecution.powerTableProgram_correct radix e (side e-1)
      (giantGeneratorBase e B) mbase (giantBase e B) (workBase e B) hRadix he
      (by rw [giant_end];omega) (by omega) (by omega) (Or.inl hGenerator) (Or.inl (by omega))
      (NLABrentKungPowerTableAlgebra.powerResidue M p (side e)) M hM hDegree
      (NLABrentKungPowerTableAlgebra.powerResidue_support e (side e) M p hM hDegree)
      {s with pc:=0} rfl
      ⟨hInput.degree,hInput.stepCount,hInput.source,hInput.modulus,hInput.tableBase,hInput.workspace⟩
      hGeneratorWords hMWords
  let final := callResult radix 5 6 result
  have hFull : execute (familiesProgram radix) (t+1) s=some final :=
    execute_call radix 5 6 (NLABrentKungPowerTableProgram.powerTableProgram radix)
      (by decide) rfl s result hpc t hRun hHalt
  refine ⟨t+1,final,hFull,rfl,by omega,?_,?_,hModulusWords,?_,hIndices,hReals⟩
  · exact hCache.transfer e source mbase B (by intro r hr hUpper;exact hIndices r (by omega))
  · simpa only [hSide,final,callResult,NLAToomDFSController.jumpState,relocateState] using hWords
  · intro x hx
    apply hMemory x
    · rcases hx with hx|hx
      · exact Or.inl hx
      · exact Or.inr (by rw [giant_end];have hEnd := workspaceEnd_ge radix e B;omega)
    · rcases hx with hx|hx
      · exact Or.inl (by omega)
      · exact Or.inr ((power_workspace_le radix e B).trans hx)

end NLABrentKungPowerFamiliesGiantCall
