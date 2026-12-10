module

public import SpectralRegularisation.Implementation.DiscriminantPaddedPrefixWork
public import SpectralRegularisation.Implementation.DiscriminantPhaseLayoutExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLADiscriminantPaddedExecution
open DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend NLAPolynomialDegree
open NLADiscriminantPaddedPrefix NLAPhaseWeightWords NLAExponentialWeightCoefficientProgram

theorem paddedPhaseProgram_correct (backend : UniformBackend) (k n m ps qs nodes B : ℕ)
    (hk : 2 ≤ k) (hn : 2 ≤ n) (hm : m ≤ n) (p q : Polynomial ℂ)
    (hMonic : p.Monic) (hSep : p.Separable) (hDegree : p.natDegree=n) (hStrict : q.natDegree<n)
    (r : ℝ) (c : ℂ) (s : MachineState) (hp : s.pc=0)
    (hGInput : NLABrentKungDiscriminantSetup.Inputs n ps qs B s)
    (hN : s.indices 40400=n+1) (hQ : s.indices 40401=n+1) (hCount : s.indices 40402=m)
    (hPS : s.indices 40404=ps) (hQS : s.indices 40405=qs) (hNodes : s.indices 40406=nodes)
    (hnWord : s.indices 40500=n) (hr : s.registers 43=r) (hClose : ‖coefficientInput s-c‖ ≤ 1/100)
    (hPBefore : ps+2*(n+1) ≤ B) (hQBefore : qs+2*(n+1) ≤ B) (hNodesBefore : nodes+2*m ≤ B)
    (hPWords : ∀ i<n+1,readComplex s.memory ps i=p.coeff i)
    (hQWords : ∀ i<n+1,readComplex s.memory qs i=q.coeff i) :
    ∃ F Ab eb A ea ticks f j z, 0<(2*n+1) ∧ (2*n+1) ≤ 4*n+3 ∧ B ≤ F ∧ Ab=2^eb ∧ A=2^ea ∧
      execute (paddedPhaseProgram backend k) ticks s=some f ∧ Halted (paddedPhaseProgram backend k) f ∧
      (ticks:ℝ) ≤ gClock backend n+
        (3*eb+20+NLAFastWeightedPhaseProgram.wholeClock k (2*n+1) A (n+1) (n+1) m (2*n):ℕ)+10 ∧
      f.indices 1=j ∧ j ≤ 2*n ∧ f.indices 40519=Ab ∧
      1 ≤ Ab ∧ NLADyadicWeightBudget.coordinateBudget (coefficientInput s) ≤ (Ab:ℝ) ∧
      (Ab:ℝ) ≤ 2*NLADyadicWeightBudget.coordinateBudget (coefficientInput s) ∧ A ≤ 2*Ab ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=(r:ℂ)*z ∧
      (1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1+1/(500*(NLAFastComputedPhaseProgram.degreeBudget (2*n+1) Ab:ℝ))) ∧
      (∀ w : ℂ,‖w‖=1 → (9/10:ℝ)*‖(p-Polynomial.C ((r:ℂ)*w)*q).discr*Complex.exp ((-c)*w)‖ ≤
        ‖(p-Polynomial.C (⟨f.registers 4,f.registers 5⟩:ℂ)*q).discr*Complex.exp ((-c)*z)‖) ∧
      (∀ i<m,‖p.eval (readComplex s.memory nodes i)‖/
          (10*NLAWeightedPhaseTrials.weightedDenominator n (NLAFastComputedPhaseProgram.degreeBudget (2*n+1) Ab)) ≤
        ‖p.eval (readComplex s.memory nodes i)-(⟨f.registers 4,f.registers 5⟩:ℂ)*q.eval (readComplex s.memory nodes i)‖) ∧
      (∀ x : ℕ,x<B ∨ max F (NLAFastWeightedPhaseProgram.wholeEnd k (2*n+1) A (n+1) (n+1) m (2*n) F) ≤ x →
        f.memory x=s.memory x) ∧
      (∀ i : ℕ,40520 ≤ i → f.indices i=s.indices i) ∧ (∀ v : ℕ,73 ≤ v → f.registers v=s.registers v) := by
  obtain ⟨g,scale,gs,F,tpre,v,H⟩:=prefix_correct backend k n ps qs B p q
    hMonic hSep hDegree hStrict s hp hGInput hnWord hPBefore hQBefore hPWords hQWords
  obtain ⟨Ab,eb,A,ea,t,f,j,z,Hout⟩:=NLADiscriminantPhaseLayoutExecution.phase_after_prefix
    (phaseLayout backend) (gClock backend n) k n m ps qs nodes B hk hn hm p q hMonic hSep hDegree hStrict
    r c s hp hN hQ hCount hPS hQS hNodes hnWord hr hClose hPBefore hQBefore hNodesBefore hPWords hQWords
    g scale (2*n+1) gs F tpre v H
  exact ⟨F,Ab,eb,A,ea,t,f,j,z,Hout⟩

end NLADiscriminantPaddedExecution
