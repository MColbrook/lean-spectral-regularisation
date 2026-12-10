module

public import SpectralRegularisation.Implementation.DiscriminantPaddedPhaseCallerWork
public import SpectralRegularisation.Implementation.PhasePaddedBudgetAcceptedWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLADiscriminantPaddedExecution
open DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend NLAPolynomialDegree
open NLADiscriminantPaddedPrefix NLAPhaseWeightWords NLAExponentialWeightCoefficientProgram

theorem paddedPhaseProgram_paper_correct (backend : UniformBackend) (k n m ps qs nodes B : ℕ)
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
      (1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1+1/(500*(2*(n:ℝ)+64*Ab))) ∧
      (∀ w : ℂ,‖w‖=1 → (9/10:ℝ)*‖(p-Polynomial.C ((r:ℂ)*w)*q).discr*Complex.exp ((-c)*w)‖ ≤
        ‖(p-Polynomial.C (⟨f.registers 4,f.registers 5⟩:ℂ)*q).discr*Complex.exp ((-c)*z)‖) ∧
      (∀ i<m,‖p.eval (readComplex s.memory nodes i)‖/
          (65536*(n:ℝ)*(2*(n:ℝ)+64*Ab)) ≤
        ‖p.eval (readComplex s.memory nodes i)-(⟨f.registers 4,f.registers 5⟩:ℂ)*q.eval (readComplex s.memory nodes i)‖) ∧
      (∀ x : ℕ,x<B ∨ max F (NLAFastWeightedPhaseProgram.wholeEnd k (2*n+1) A (n+1) (n+1) m (2*n) F) ≤ x →
        f.memory x=s.memory x) ∧
      (∀ i : ℕ,40520 ≤ i → f.indices i=s.indices i) ∧ (∀ v : ℕ,73 ≤ v → f.registers v=s.registers v) := by
  obtain ⟨F,Ab,eb,A,ea,t,f,j,z,hKpos,hKB,hF,hAb,hA,he,hh,ht,hj,hjM,hAbF,hAbPos,hAbLow,hAbUp,hAA,hPhysical,hNorm,hTrue,hSafe,hmemory,hmetadata,hreals⟩:=
    paddedPhaseProgram_correct backend k n m ps qs nodes B hk hn hm p q hMonic hSep hDegree hStrict
      r c s hp hGInput hN hQ hCount hPS hQS hNodes hnWord hr hClose hPBefore hQBefore hNodesBefore hPWords hQWords
  have hBudget : (NLAFastComputedPhaseProgram.degreeBudget (2*n+1) Ab:ℝ)=1+2*(n:ℝ)+128*Ab := by
    simp only [NLAFastComputedPhaseProgram.degreeBudget,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  refine ⟨F,Ab,eb,A,ea,t,f,j,z,hKpos,hKB,hF,hAb,hA,he,hh,ht,hj,hjM,hAbF,hAbPos,hAbLow,hAbUp,hAA,hPhysical,?_,hTrue,?_,hmemory,hmetadata,hreals⟩
  · refine ⟨hNorm.1,?_⟩
    apply NLAPhasePaddedBudget.radius_bound_transfer 1 n Ab (by omega) hAbPos
    simpa only [hBudget,Nat.cast_one] using hNorm.2
  · intro i hi
    apply NLAPhasePaddedBudget.node_bound_transfer 1 n Ab (by omega) hAbPos (by omega)
      _ _ (norm_nonneg _)
    simpa only [NLAWeightedPhaseTrials.weightedDenominator,hBudget,Nat.cast_one] using hSafe i hi

end NLADiscriminantPaddedExecution
