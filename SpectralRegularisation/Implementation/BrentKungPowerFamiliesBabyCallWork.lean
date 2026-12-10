module

public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesGeometryWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerFamiliesBabyCall
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABrentKungPowerFamiliesProgram NLABrentKungPowerFamiliesLayout NLABrentKungPowerFamiliesGeometry

/-- The first actual table call consumes the derived raw arguments, and its
extra final baby row is the ordinary coefficient input to the giant call. -/
theorem baby_call_correct (radix e source mbase B : ℕ) (hRadix : 2≤radix) (he : 0<e)
    (hSource : source+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
    (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (hp : p.degree<(e : WithBot ℕ)) (s : MachineState) (hpc : s.pc=address radix 3)
    (hCache : CacheValues e source mbase B s)
    (hInput : NLABrentKungPowerTableData.Inputs e (side e) source mbase
      (babyBase e B) (workBase e B) s)
    (hPWords : ∀ i<e,readComplex s.memory source i=p.coeff i)
    (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (familiesProgram radix) ticks s=some final ∧
      final.pc=address radix 4 ∧ ticks≤NLABrentKungPowerTableProgram.tableClock radix e (side e)+1 ∧
      CacheValues e source mbase B final ∧
      (∀ r<side e+1,∀ i<e,readComplex final.memory
        (NLABrentKungPowerTableData.rowBase e (babyBase e B) r) i=
        (NLABrentKungPowerTableAlgebra.powerResidue M p r).coeff i) ∧
      (∀ i<e,readComplex final.memory source i=p.coeff i) ∧
      (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
      (∀ x,x<B ∨ workspaceEnd radix e B≤x → final.memory x=s.memory x) ∧
      (∀ r,2760≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  obtain ⟨hBG,hGT,hTL,hLW⟩ := base_chain e B
  have hBW := workBase_ge e B
  obtain ⟨t,result,hRun,hHalt,hPc,hClock,hN,hRows,hBase,hLast,hEnd,hWords,hSourceWords,hModulusWords,
      hMemory,hIndices,hReals⟩ :=
    NLABrentKungPowerTableExecution.powerTableProgram_correct radix e (side e) source mbase
      (babyBase e B) (workBase e B) hRadix he (by rw [baby_end];omega)
      (by omega) (by omega) (Or.inl hSource) (Or.inl hModulus)
      p M hM hDegree hp {s with pc:=0} rfl
      ⟨hInput.degree,hInput.stepCount,hInput.source,hInput.modulus,hInput.tableBase,hInput.workspace⟩
      hPWords hMWords
  let final := callResult radix 3 4 result
  have hFull : execute (familiesProgram radix) (t+1) s=some final :=
    execute_call radix 3 4 (NLABrentKungPowerTableProgram.powerTableProgram radix)
      (by decide) rfl s result hpc t hRun hHalt
  refine ⟨t+1,final,hFull,rfl,by omega,?_,hWords,hSourceWords,hModulusWords,?_,hIndices,hReals⟩
  · exact hCache.transfer e source mbase B (by intro r hr hUpper;exact hIndices r (by omega))
  · intro x hx
    apply hMemory x
    · rcases hx with hx|hx
      · exact Or.inl hx
      · exact Or.inr (by rw [baby_end];have hEnd := workspaceEnd_ge radix e B;omega)
    · rcases hx with hx|hx
      · exact Or.inl (by omega)
      · exact Or.inr ((power_workspace_le radix e B).trans hx)

end NLABrentKungPowerFamiliesBabyCall
