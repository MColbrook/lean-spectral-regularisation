module

/- Attributed actual arbitrary-query cofactor consumer port of ScalarCauchyQueryRootWork;
original source SHA256 a02e7af64944661afb630163610edc3cdcbd71bd8910ed4f0a3db4a12b0bc61c.
Actual polynomial calls use the verified fixed32 FFT backend. The internal compile-time
radix threshold is 32; every runtime dimension, independent rank, zero dimension, repeated
query, source span, Away premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyQueryQuotientWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyQueryRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientScalarCauchyQueryProgram NLAFFTClientScalarCauchyQueryData

def clock (k m r : ℕ) : ℕ :=
  26*m+NLAFFTClientPolynomialWeightedTreeExecution.treeClock k m+25+
    2*NLAFFTClientPolynomialMultipointExecution.multipointClock k (capacity m) r+31*r+80

theorem rootProgram_correct (k m r pointsBase leftBase rightBase queryBase B : ℕ) (hk : 32≤k)
    (points a b z : ℕ→ℂ) (hAway : ∀ j<r,∀ i<m,z j≠points i) (s : MachineState) (hp : s.pc=0)
    (hInput : NLAFFTClientScalarCauchyNumeratorSetup.Inputs m pointsBase leftBase rightBase B s)
    (hCount : s.indices 42105=r) (hQuery : s.indices 42106=queryBase)
    (hPointsBefore : pointsBase+2*m≤B) (hLeftBefore : leftBase+2*m≤B)
    (hRightBefore : rightBase+2*m≤B) (hQueryBefore : queryBase+2*r≤B)
    (hPoints : ∀ i<m,readComplex s.memory pointsBase i=points i)
    (hLeft : ∀ i<m,readComplex s.memory leftBase i=a i)
    (hRight : ∀ i<m,readComplex s.memory rightBase i=b i)
    (hQueries : ∀ j<r,readComplex s.memory queryBase j=z j) :
    ∃ ticks f,execute (rootProgram k) ticks s=some f ∧ Halted (rootProgram k) f ∧
      f.pc=address k 9 ∧ ticks≤clock k m r ∧
      f.indices 0=r ∧ f.indices 16=outputBase k m r B ∧ f.indices 17=finalEnd k m r B ∧
      f.indices 42319=denominatorValuesBase k m r B ∧
      B≤outputBase k m r B ∧
      (∀ j<r,readComplex f.memory (outputBase k m r B) j=
        NLAScalarCauchyNumeratorAlgebra.cauchySum m points a b (z j)) ∧
      (∀ j<r,readComplex f.memory (denominatorValuesBase k m r B) j=
        (NLAPolynomialInterpolationAlgebra.pointProduct m points).eval (z j)) ∧
      (∀ x : ℕ,x<B ∨ finalEnd k m r B≤x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,42400 ≤ i → f.indices i=s.indices i) ∧
      (∀ i : ℕ,32 ≤ i → f.registers i=s.registers i) := by
  obtain ⟨t0,u,h0⟩:=NLAFFTClientScalarCauchyQueryPrefix.prefix_correct k m r pointsBase leftBase rightBase queryBase B hk
    points a b z s hp hInput hCount hQuery hPointsBefore hLeftBefore hRightBefore hQueryBefore
    hPoints hLeft hRight hQueries
  obtain ⟨t1,v,h1⟩:=NLAFFTClientScalarCauchyQueryFirst.first_correct k m r pointsBase leftBase rightBase queryBase B t0 hk
    points a b z s u hQueryBefore h0
  obtain ⟨t2,w,h2⟩:=NLAFFTClientScalarCauchyQuerySecond.second_correct k m r pointsBase leftBase rightBase queryBase B t1 hk
    points a b z u v h1
  obtain ⟨t3,f,h3⟩:=NLAFFTClientScalarCauchyQueryQuotient.quotient_correct k m r pointsBase leftBase rightBase queryBase B t2
    points a b z hAway v w h2
  have hBFirst : B≤firstArena k m B:=firstArena_ge k m B
  have hFirstEnd : firstArena k m B≤firstEnd k m r B:=
    NLAFFTClientScalarCauchyQuerySecond.arenaEnd_ge k (capacity m) r (firstArena k m B)
  have hOutput : firstEnd k m r B≤outputBase k m r B:=
    NLAFFTClientScalarCauchyQuerySecond.arenaEnd_ge k (capacity m) r (firstEnd k m r B)
  have hFinal : outputBase k m r B≤finalEnd k m r B:=by unfold finalEnd;omega
  refine ⟨((t0+t1)+t2)+t3,f,?_,h3.halt,h3.pc,?_,h3.count,h3.output,h3.frontier,
    h3.denominator_output,hBFirst.trans (hFirstEnd.trans hOutput),h3.values,h3.denominator_values,?_,?_,?_⟩
  · rw [execute_add,execute_add,execute_add,h0.execution,Option.bind_some,h1.execution,
      Option.bind_some,h2.execution,Option.bind_some]
    exact h3.execution
  · have a0:=h0.clock;have a1:=h1.clock;have a2:=h2.clock;have a3:=h3.clock
    unfold clock
    omega
  · intro x hx
    have hq : x<outputBase k m r B ∨ finalEnd k m r B≤x := by
      rcases hx with hx|hx
      · left;omega
      · exact Or.inr hx
    have hd : x<firstEnd k m r B ∨ outputBase k m r B≤x := by
      rcases hx with hx|hx
      · left;omega
      · right;omega
    have hn : x<firstArena k m B ∨ firstEnd k m r B≤x := by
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

end NLAFFTClientScalarCauchyQueryRoot
