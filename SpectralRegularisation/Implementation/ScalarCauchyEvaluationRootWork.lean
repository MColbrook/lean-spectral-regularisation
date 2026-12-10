module

public import SpectralRegularisation.Implementation.ScalarCauchyEvaluationQuotientWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAScalarCauchyEvaluationRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAScalarCauchyEvaluationProgram NLAScalarCauchyEvaluationData

def clock (k m : ℕ) : ℕ :=
  26*m+NLAPolynomialWeightedTreeExecution.treeClock k m+25+
    2*NLAPolynomialMultipointExecution.multipointClock k (capacity m) (samples m)+40*samples m+73

theorem rootProgram_correct (k m pointsBase leftBase rightBase B : ℕ) (hk : 2≤k)
    (points a b : ℕ→ℂ) (hNorm : ∀ i<m,‖points i‖≤2) (s : MachineState) (hp : s.pc=0)
    (hInput : NLAScalarCauchyNumeratorSetup.Inputs m pointsBase leftBase rightBase B s)
    (hPointsBefore : pointsBase+2*m≤B) (hLeftBefore : leftBase+2*m≤B)
    (hRightBefore : rightBase+2*m≤B)
    (hPoints : ∀ i<m,readComplex s.memory pointsBase i=points i)
    (hLeft : ∀ i<m,readComplex s.memory leftBase i=a i)
    (hRight : ∀ i<m,readComplex s.memory rightBase i=b i) :
    ∃ ticks f,execute (rootProgram k) ticks s=some f ∧ Halted (rootProgram k) f ∧
      f.pc=address k 11 ∧ ticks≤clock k m ∧
      f.indices 0=samples m ∧ f.indices 16=outputBase k m B ∧ f.indices 17=finalEnd k m B ∧
      f.indices 42319=NLAScalarCauchyEvaluationMetadata.denominatorValuesBase k m B ∧
      B≤outputBase k m B ∧
      (∀ j<samples m,readComplex f.memory (outputBase k m B) j=
        NLAScalarCauchyNumeratorAlgebra.cauchySum m points a b (NLAScalarCauchyExternalNodes.point (samples m) j)) ∧
      (∀ j<samples m,readComplex f.memory (NLAScalarCauchyEvaluationMetadata.denominatorValuesBase k m B) j=
        (NLAPolynomialInterpolationAlgebra.pointProduct m points).eval (NLAScalarCauchyExternalNodes.point (samples m) j)) ∧
      (∀ x : ℕ,x<B ∨ finalEnd k m B≤x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,42400 ≤ i → f.indices i=s.indices i) ∧
      (∀ i : ℕ,32 ≤ i → f.registers i=s.registers i) := by
  obtain ⟨t0,u,h0⟩:=NLAScalarCauchyEvaluationPrefix.prefix_correct k m pointsBase leftBase rightBase B hk
    points a b s hp hInput hPointsBefore hLeftBefore hRightBefore hPoints hLeft hRight
  obtain ⟨t1,v,h1⟩:=NLAScalarCauchyEvaluationFirst.first_correct k m pointsBase leftBase rightBase B hk
    points a b u h0.pc h0.geometry h0.numerator_words h0.denominator_words h0.node_words
  obtain ⟨t2,w,h2⟩:=NLAScalarCauchyEvaluationSecond.second_correct k m pointsBase leftBase rightBase B t1 hk
    points a b u v h1
  obtain ⟨t3,f,h3⟩:=NLAScalarCauchyEvaluationQuotient.quotient_correct k m pointsBase leftBase rightBase B t2
    points a b hNorm v w h2
  have hBNode : B≤nodeBase k m B := by
    have h:=NLAScalarCauchyNumeratorSetup.endAddress_ge k m B
    unfold NLAScalarCauchyNumeratorSetup.treeBase at h
    exact (by omega : B≤NLAScalarCauchyNumeratorSetup.endAddress k m B)
  have hBFirst : B≤firstArena k m B:=by unfold firstArena;omega
  have hFirstEnd : firstArena k m B≤firstEnd k m B:=
    NLAScalarCauchyEvaluationSecond.arenaEnd_ge k (capacity m) (samples m) (firstArena k m B)
  have hOutput : firstEnd k m B≤outputBase k m B:=
    NLAScalarCauchyEvaluationSecond.arenaEnd_ge k (capacity m) (samples m) (firstEnd k m B)
  have hFinal : outputBase k m B≤finalEnd k m B:=by unfold finalEnd;omega
  refine ⟨((t0+t1)+t2)+t3,f,?_,h3.halt,h3.pc,?_,h3.count,h3.output,h3.frontier,
    h3.denominator_output,hBFirst.trans (hFirstEnd.trans hOutput),h3.values,h3.denominator_values,?_,?_,?_⟩
  · rw [execute_add,execute_add,execute_add,h0.execution,Option.bind_some,h1.execution,
      Option.bind_some,h2.execution,Option.bind_some]
    exact h3.execution
  · have a0:=h0.clock;have a1:=h1.clock;have a2:=h2.clock;have a3:=h3.clock
    unfold clock
    omega
  · intro x hx
    have hq : x<outputBase k m B ∨ finalEnd k m B≤x := by
      rcases hx with hx|hx
      · left;omega
      · exact Or.inr hx
    have hd : x<firstEnd k m B ∨ outputBase k m B≤x := by
      rcases hx with hx|hx
      · left;omega
      · right;omega
    have hn : x<firstArena k m B ∨ firstEnd k m B≤x := by
      rcases hx with hx|hx
      · left;omega
      · right;omega
    have hp' : x<B ∨ firstArena k m B≤x := by
      rcases hx with hx|hx
      · exact Or.inl hx
      · right;omega
    exact (h3.memory x hq).trans ((h2.memory x hd).trans ((h1.memory x hn).trans (h0.memory x hp')))
  · intro i hi
    exact (h3.indices i hi).trans ((h2.indices i hi).trans ((h1.indices i hi).trans (h0.indices i hi)))
  · intro i hi
    exact (h3.registers i hi).trans ((h2.registers i hi).trans ((h1.registers i hi).trans (h0.registers i hi)))

end NLAScalarCauchyEvaluationRoot
