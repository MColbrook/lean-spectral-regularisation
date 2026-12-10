module

public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesArgumentsWork
public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesGeometryWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerFamiliesTransposeCall
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABrentKungPowerFamiliesProgram NLABrentKungPowerFamiliesLayout NLABrentKungPowerFamiliesGeometry

theorem readComplex_row (memory : ℕ → ℝ) (e base row i : ℕ) :
    readComplex memory (NLABrentKungPowerTableData.rowBase e base row) i=
      readComplex memory base (e*row+i) := by
  apply Complex.ext <;> dsimp [readComplex,NLABrentKungPowerTableData.rowBase]
  all_goals congr 1 <;> ring

/-- The extra stored baby row supplies the conservative source gap required
by the old gather primitive. The output is the ordinary, nonconjugate table. -/
theorem transpose_call_correct (radix e source mbase B : ℕ) (p M : Polynomial ℂ)
    (s : MachineState) (hpc : s.pc=address radix 7) (hCache : CacheValues e source mbase B s)
    (hInput : NLAOrdinaryRectangularTransposeData.Inputs (side e) e (babyBase e B) (transposeBase e B) s)
    (hBaby : ∀ a<side e,∀ i<e,readComplex s.memory
      (NLABrentKungPowerTableData.rowBase e (babyBase e B) a) i=
      (NLABrentKungPowerTableAlgebra.powerResidue M p a).coeff i) :
    ∃ ticks final,execute (familiesProgram radix) ticks s=some final ∧
      final.pc=address radix 8 ∧ ticks≤NLAOrdinaryRectangularTransposeProgram.transposeClock (side e) e+1 ∧
      CacheValues e source mbase B final ∧
      (∀ i<e,∀ a<side e,readComplex final.memory (transposeBase e B) ((side e)*i+a)=
        (NLABrentKungPowerTableAlgebra.powerResidue M p a).coeff i) ∧
      (∀ x,(x<transposeBase e B ∨ laurentBase e B≤x) → final.memory x=s.memory x) ∧
      (∀ r,3260≤r → final.indices r=s.indices r) ∧
      (∀ r,1≤r → final.registers r=s.registers r) := by
  have hSeparate : NLAOrdinaryRectangularTransposeData.Separated (side e) e (babyBase e B) (transposeBase e B) :=
    Or.inr (transpose_source_gap e B)
  obtain ⟨t,result,hRun,hHalt,hPc,hClock,hRows,hCols,hOutput,hEnd,hValues,hMemory,hIndices,hReals⟩ :=
    NLAOrdinaryRectangularTransposeExecution.transposeProgram_correct (side e) e (babyBase e B)
      (transposeBase e B) hSeparate {s with pc:=0} rfl
      ⟨hInput.rowCount,hInput.columnCount,hInput.sourceBase,hInput.outputBase⟩
  let final := callResult radix 7 8 result
  have hFull : execute (familiesProgram radix) (t+1) s=some final :=
    execute_call radix 7 8 NLAOrdinaryRectangularTransposeProgram.transposeProgram
      (by decide) rfl s result hpc t hRun hHalt
  refine ⟨t+1,final,hFull,rfl,by omega,?_,?_,?_,hIndices,hReals⟩
  · exact hCache.transfer e source mbase B (by intro r hr hUpper;exact hIndices r (by omega))
  · intro i hi a ha
    change NLAToomStridedGather.complexWord result.memory (transposeBase e B) ((side e)*i+a)=_
    rw [hValues i hi a ha]
    change readComplex s.memory (babyBase e B) (e*a+i)=_
    rw [←readComplex_row]
    exact hBaby a ha i hi
  · intro x hx
    exact hMemory x (by simpa only [transpose_end e B] using hx)

end NLABrentKungPowerFamiliesTransposeCall
