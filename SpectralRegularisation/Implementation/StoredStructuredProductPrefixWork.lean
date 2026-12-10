module

public import SpectralRegularisation.Implementation.StoredStructuredProductNumeratorCallWork
public import SpectralRegularisation.Implementation.StoredStructuredProductDiagonalCallWork

@[expose] public section

noncomputable section
namespace NLAStoredStructuredProductPrefix
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStoredStructuredProductProgram NLAStoredStructuredProductSetup
  NLAStoredStructuredProductNumeratorCall NLAStoredStructuredProductDiagonalCall
open NLASkinnyDenseSetup (readRect_low_frame)

def prefixSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program allocationArguments,NLAStructuredProductNumeratorProgram.numeratorProgram scheme,
  program diagonalArguments,NLADiagonalProductProgram.diagonalProgram]

theorem prefix_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (h : Inputs d s) :
    ∃ ticks final, ChainExecution (prefixSources scheme) s ticks final ∧
      ticks ≤ NLAStructuredProductNumeratorProgram.numeratorClock q R (numeratorData d)+
        (18*d.n*d.n+15*d.n+6)+allocationArguments.length+8 ∧
      readRect final.memory (freshBase d) d.n d.n =
        readRect s.memory d.ua d.n d.w*(readRect s.memory d.va d.w d.n*readRect s.memory d.b d.n d.n)+
          (readRect s.memory d.a d.n d.n*readRect s.memory d.ub d.n d.w)*readRect s.memory d.vb d.w d.n ∧
      (∀ i : Fin d.n, NLAComplexScalarProduct.complexWord final.memory (diagonalBase d+2*i.val) =
        (readRect s.memory d.a d.n d.n*readRect s.memory d.b d.n d.n) i i) ∧
      Caches d final ∧
      (∀ x, x < freshBase d ∨ workspaceEnd q R d ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 3600 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨allocated,hAllocation,hCache,hInner,hmA,hrA,hiA⟩ := allocation_trace d s h
  obtain ⟨tn,numerated,heN,htN,hN,hNC,hmN,hiN,hrN⟩ := numerator_call scheme hq d allocated hCache hInner
  rw [hmA] at hN hmN
  have hLowN (x : ℕ) (hx : x < freshBase d) : numerated.memory x = s.memory x := hmN x (Or.inl hx)
  have hAValue := readRect_low_frame s.memory numerated.memory d.a d.n d.n (freshBase d)
    (by simpa only [squareWords] using (original_ends_before_fresh d).1) hLowN
  have hBValue := readRect_low_frame s.memory numerated.memory d.b d.n d.n (freshBase d)
    (by simpa only [squareWords] using (original_ends_before_fresh d).2.1) hLowN
  obtain ⟨td,final,heD,htD,hD,hFinal,hmD,hiD,hrD⟩ := diagonal_call d numerated hNC
  rw [hAValue,hBValue] at hD
  have hLowD (x : ℕ) (hx : x < diagonalBase d) : final.memory x = numerated.memory x := hmD x (Or.inl hx)
  have hNFinal := readRect_low_frame numerated.memory final.memory (freshBase d) d.n d.n (diagonalBase d)
    (by simp [diagonalBase,squareWords]) hLowD
  rw [hN] at hNFinal
  have hAll := NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append hAllocation heN) heD
  refine ⟨allocationArguments.length+1+tn+td,final,?_,by omega,hNFinal,hD,hFinal,?_,?_,?_⟩
  · simpa only [prefixSources,List.cons_append,List.nil_append] using hAll
  · intro x hx
    have hF : freshBase d ≤ diagonalBase d := by simp [diagonalBase]
    have hDFrame : x < diagonalBase d ∨ diagonalBase d+2*d.n ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl (hx.trans_le hF)
      · right
        have he : localEnd d ≤ x := (le_max_left _ _).trans hx
        exact he
    exact (hmD x hDFrame).trans (hmN x hx)
  · intro i hi
    exact (hiD i (by omega)).trans ((hiN i (by omega)).trans (hiA i hi))
  · intro i hi
    exact (hrD i hi).trans ((hrN i (by omega)).trans (congrFun hrA i))

end NLAStoredStructuredProductPrefix
