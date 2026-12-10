module

public import SpectralRegularisation.Implementation.StoredStructuredProductSetupWork

@[expose] public section

noncomputable section
namespace NLAStoredStructuredProductNumeratorCall
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStoredStructuredProductProgram NLAStoredStructuredProductSetup

def workspaceEnd (q R : ℕ) (d : Data) : ℕ := max (localEnd d)
  (NLAStructuredProductNumeratorRoot.workspaceEnd q R (numeratorData d))

theorem numerator_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (h : Caches d s)
    (hInner : NLAStructuredProductNumeratorProgram.Inputs (numeratorData d) s) :
    ∃ ticks final, ChainExecution [NLAStructuredProductNumeratorProgram.numeratorProgram scheme] s ticks final ∧
      ticks ≤ NLAStructuredProductNumeratorProgram.numeratorClock q R (numeratorData d)+1 ∧
      readRect final.memory (freshBase d) d.n d.n =
        readRect s.memory d.ua d.n d.w*(readRect s.memory d.va d.w d.n*readRect s.memory d.b d.n d.n)+
          (readRect s.memory d.a d.n d.n*readRect s.memory d.ub d.n d.w)*readRect s.memory d.vb d.w d.n ∧
      Caches d final ∧
      (∀ x, x < freshBase d ∨ workspaceEnd q R d ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 3500 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  have hSource : NLAStructuredProductNumeratorProgram.Inputs (numeratorData d) {s with pc := 0} :=
    ⟨hInner.n_eq,hInner.w_eq,hInner.a_eq,hInner.b_eq,hInner.ua_eq,hInner.va_eq,
      hInner.ub_eq,hInner.vb_eq,hInner.output_eq⟩
  obtain ⟨t,final,he,hh,hpc,ht,hValue,hInnerFinal,hm,hi,hr⟩ :=
    NLAStructuredProductNumeratorRoot.numeratorProgram_correct scheme hq (numeratorData d) {s with pc := 0} rfl hSource
  have hFresh : freshBase d ≤ NLAStructuredProductNumeratorProgram.freshBase (numeratorData d) := by
    simp only [NLAStructuredProductNumeratorProgram.freshBase,numeratorData]
    omega
  refine ⟨t+1+0,final,ChainExecution.cons _ [] s final final t 0 he hh (ChainExecution.nil final),
    by omega,?_,Caches.transfer d h (by intro i hlo hhi;exact hi i (by omega)),?_,?_,hr⟩
  · exact hValue
  · intro x hx
    have ho : x < (numeratorData d).output ∨
        (numeratorData d).output+NLAStructuredProductNumeratorProgram.squareWords (numeratorData d) ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl hx
      · right
        have hEnd : localEnd d ≤ x := (le_max_left _ _).trans hx
        change freshBase d+2*d.n*d.n ≤ x
        simp only [localEnd,diagonalBase,squareWords] at hEnd
        omega
    have hw : x < NLAStructuredProductNumeratorProgram.freshBase (numeratorData d) ∨
        NLAStructuredProductNumeratorRoot.workspaceEnd q R (numeratorData d) ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl (hx.trans_le hFresh)
      · exact Or.inr ((le_max_right _ _).trans hx)
    exact hm x ho hw
  · intro i hi';exact hi i (by omega)

end NLAStoredStructuredProductNumeratorCall
