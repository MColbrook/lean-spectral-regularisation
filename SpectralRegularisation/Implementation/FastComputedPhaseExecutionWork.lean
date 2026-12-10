module

public import SpectralRegularisation.Implementation.FastComputedPhaseSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFastComputedPhaseExecution
open DeterministicSpectralRegularisation NLAFastComputedPhaseProgram NLAFastComputedPhaseSetup
open NLAPhaseWeightWords NLAPhaseRadialCircleExecution NLAExponentialWeightCoefficientProgram

theorem computedProgram_words_correct (k K N Q m n gs ps qs nodes B : ℕ) (hk : 2 ≤ k)
    (hn : 2 ≤ n) (hm : m ≤ n) (hKpos : 0<K) (r : ℝ) (c : ℂ)
    (s : MachineState) (hp : s.pc=0)
    (hK : s.indices 40300=K) (hGS : s.indices 40301=gs) (hB : s.indices 40302=B)
    (hN : s.indices 40400=N) (hQ : s.indices 40401=Q) (hCount : s.indices 40402=m)
    (hPS : s.indices 40404=ps) (hQS : s.indices 40405=qs) (hNodes : s.indices 40406=nodes)
    (hnWord : s.indices 40500=n) (hr : s.registers 43=r)
    (hClose : ‖coefficientInput s-c‖ ≤ 1/100)
    (hGBefore : gs+2*K ≤ B) (hPBefore : ps+2*N ≤ B) (hQBefore : qs+2*Q ≤ B)
    (hNodesBefore : nodes+2*m ≤ B) :
    ∃ Ab eb A ea ticks f j z, Ab=2^eb ∧ A=2^ea ∧
      execute (computedProgram k) ticks s=some f ∧ Halted (computedProgram k) f ∧
      ticks ≤ 3*eb+20+NLAFastWeightedPhaseProgram.wholeClock k K A N Q m (2*n) ∧
      f.indices 1=j ∧ j ≤ 2*n ∧ f.indices 40519=Ab ∧ f.indices 40515=degreeBudget K Ab ∧
      1 ≤ Ab ∧ NLADyadicWeightBudget.coordinateBudget (coefficientInput s) ≤ (Ab:ℝ) ∧
      (Ab:ℝ) ≤ 2*NLADyadicWeightBudget.coordinateBudget (coefficientInput s) ∧ A ≤ 2*Ab ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=(r:ℂ)*z ∧
      (1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1+1/(500*(degreeBudget K Ab:ℝ))) ∧
      (∀ w : ℂ, ‖w‖=1 → (9/10:ℝ)*
        ‖(radialPolynomial r (coefficientPolynomial s.memory gs K)).eval w*Complex.exp ((-c)*w)‖ ≤ ‖(radialPolynomial r (coefficientPolynomial s.memory gs K)).eval z*Complex.exp ((-c)*z)‖) ∧
      (∀ i<m, ‖(coefficientPolynomial s.memory ps N).eval (NLAPolynomialDegree.readComplex s.memory nodes i)‖/
          (10*NLAWeightedPhaseTrials.weightedDenominator n (degreeBudget K Ab)) ≤ ‖(coefficientPolynomial s.memory ps N).eval (NLAPolynomialDegree.readComplex s.memory nodes i)-
          (⟨f.registers 4,f.registers 5⟩:ℂ)*(coefficientPolynomial s.memory qs Q).eval
            (NLAPolynomialDegree.readComplex s.memory nodes i)‖) ∧
      (∀ x : ℕ,x<B ∨ NLAFastWeightedPhaseProgram.wholeEnd k K A N Q m (2*n) B ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ, 40520 ≤ i → f.indices i=s.indices i) ∧
      (∀ v : ℕ, 51 ≤ v → f.registers v=s.registers v) := by
  obtain ⟨Ab,eb,u,hAb,heB,hsB,hpu,hAbWord,hAbReal,hBudgetReal,hAbPos,hAbLow,hAbUp,hBt,hmB,hiB,hrB⟩:=
    NLADyadicWeightBudget.budgetProgram_in_caller [] (setupBlock++phaseTail k) budgetStop
      (coefficientInput s) s (by simpa using hp) rfl
  rw [←as_budget_embed] at heB hsB
  let u1:=budgetJump u
  have heJ : execute (computedProgram k) 1 u=some u1 := budgetJump_execute k u hsB
  let v:=prepared u1
  have heS : execute (computedProgram k) 9 u1=some v := setup_execute k u1 rfl
  have hLow : ∀ i : ℕ,i<40510 → i≠40403 → i≠17 → v.indices i=s.indices i := by
    intro i hi hM h17
    have hpi:=prepared_indices u1 i (by omega)
    have hji : u1.indices i=u.indices i := by
      simp [u1,budgetJump,Function.update_of_ne (by omega : i≠40510)]
    exact hpi.trans (hji.trans (hiB i h17))
  have hvK : v.indices 40300=K := (hLow _ (by omega) (by omega) (by omega)).trans hK
  have hvn : u1.indices 40500=n := by
    change (Function.update u.indices 40510 0) 40500=n
    simpa using (hiB 40500 (by decide)).trans hnWord
  obtain ⟨hvM,hvJ,hvAb,hvD⟩:=prepared_fields K Ab n u1
    (by simpa [u1,budgetJump] using (hiB 40300 (by decide)).trans hK)
    (by simpa [u1,budgetJump] using hAbWord) hvn (by simp [u1,budgetJump])
  have hmV : v.memory=s.memory := (prepared_memory u1).trans hmB
  have hrV : ∀ i : ℕ,5 ≤ i → i≠44 → v.registers i=s.registers i := by
    intro i hi h44
    exact (prepared_registers u1 i h44).trans (hrB i hi)
  have hcV : coefficientInput v=coefficientInput s := by
    apply Complex.ext <;> simp [coefficientInput,hrV 20 (by decide) (by decide),hrV 21 (by decide) (by decide)]
  have hJ : 0<degreeBudget K Ab := by unfold degreeBudget;omega
  obtain ⟨hD,hSpacing⟩:=NLAWeightedPhaseTrials.denominator_bounds n (degreeBudget K Ab) hn hJ
  obtain ⟨A,ea,tp,f,j,z0,hA,heP,hsP,htP,hj,hjM,hSaved,hz0,hPhysical,hNear,hNodesP,hAPos,hALow,hAUp,hmP,hiP,hrP⟩:=
    NLAFastWeightedPhaseWords.phaseProgram_words_in_caller beforePhase [] .halt
      k K N Q m (2*n) gs ps qs nodes B hk r
      (NLAWeightedPhaseTrials.weightedDenominator n (degreeBudget K Ab)) hKpos
      hGBefore hPBefore hQBefore hNodesBefore hD (by push_cast; nlinarith)
      (by omega) v (by simp [v,prepared,beforePhase_length]) hvK
      ((hLow _ (by omega) (by omega) (by omega)).trans hGS)
      ((hLow _ (by omega) (by omega) (by omega)).trans hB)
      ((hLow _ (by omega) (by omega) (by omega)).trans hN)
      ((hLow _ (by omega) (by omega) (by omega)).trans hQ)
      ((hLow _ (by omega) (by omega) (by omega)).trans hCount) hvM
      ((hLow _ (by omega) (by omega) (by omega)).trans hPS)
      ((hLow _ (by omega) (by omega) (by omega)).trans hQS)
      ((hLow _ (by omega) (by omega) (by omega)).trans hNodes)
      ((hrV 43 (by decide) (by decide)).trans hr) hvD
  change execute (computedProgram k) tp v=some f at heP
  change (computedProgram k)[f.pc]?=some .halt at hsP
  simp only [hmV,hcV] at hNear hNodesP hALow hAUp
  have hAA : A ≤ 2*Ab := by
    have : (A:ℝ) ≤ 2*(Ab:ℝ) := by linarith
    exact_mod_cast this
  have hd : (radialPolynomial r (coefficientPolynomial s.memory gs K)).natDegree ≤ K := by
    have hdeg:=NLAGeometricCoefficientScalePolynomial.scaledPolynomial_degree_lt K 1 r
      (coefficientPolynomial s.memory gs K) (coefficientPolynomial_degree s.memory gs K)
    have hnat:=NLAPhaseRadialCircleSetup.natDegree_lt_of_degree_lt K hKpos _ hdeg
    exact Nat.le_of_lt hnat
  have hprod:=NLAExponentialWeightApproximation.weighted_product_natDegree
    (radialPolynomial r (coefficientPolynomial s.memory gs K)) K A (coefficientInput s) hd
  have hprodJ : (radialPolynomial r (coefficientPolynomial s.memory gs K)*
      NLAExponentialWeightApproximation.weightPolynomial (coefficientInput s) (64*A)).natDegree ≤ degreeBudget K Ab := by
    unfold degreeBudget;omega
  obtain ⟨hNorm,hTrue⟩:=NLAFastWeightedPhaseAnalytic.all_trials_true_objective n (degreeBudget K Ab) A j hn hJ hjM
    (radialPolynomial r (coefficientPolynomial s.memory gs K)) c (coefficientInput s) z0 hz0
    hALow hClose hprodJ hNear
  let z:=NLAPhaseTrialResult.trialValue z0 (NLAWeightedPhaseTrials.weightedDenominator n (degreeBudget K Ab)) j
  refine ⟨Ab,eb,A,ea,(3*eb+10)+1+9+tp,f,j,z,hAb,hA,?_,hsP,by omega,hj,hjM,?_,?_,hAbPos,hAbLow,hAbUp,hAA,hPhysical,hNorm,hTrue,hNodesP,?_,?_,?_⟩
  · rw [execute_add,execute_add,execute_add,heB,Option.bind_some,heJ,Option.bind_some,heS,Option.bind_some];exact heP
  · exact (hiP 40519 (by decide)).trans hvAb
  · exact (hiP 40515 (by decide)).trans hvJ
  · intro x hx;exact (hmP x hx).trans (congrFun hmV x)
  · intro i hi
    rw [hiP i (by omega),prepared_indices u1 i (by omega)]
    change (Function.update u.indices 40510 0) i=s.indices i
    simpa only [Function.update_of_ne (by omega : i≠40510)] using hiB i (by omega)
  · intro i hi;exact (hrP i hi).trans (hrV i (by omega) (by omega))

end NLAFastComputedPhaseExecution
