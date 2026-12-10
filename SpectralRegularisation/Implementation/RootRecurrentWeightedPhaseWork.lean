module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseExecutionWork

@[expose] public section
/-! Charged weighted phase binding for general current proxy matrices. The machine and wrapper trace are reused from RootFirstIndividualPhaseExecutionWork, the raw clock and weighted discriminant inequality from DiscriminantPaddedRuntimeWork. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecurrentPhase
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAExternalUniformMatrixBackend NLARootFirstIndividualPhase

structure WeightedKernel (backend : UniformBackend) (n : ℕ) (p q : Polynomial ℂ)
    (r : ℝ) (c : ℂ) (initial final : MachineState) (ticks F Ab A j : ℕ) (z : ℂ) : Prop where
  execution : execute (NLADiscriminantPaddedPrefix.paddedPhaseProgram backend 128)
    ticks {ready initial with pc:=0}=some final
  halted : Halted (NLADiscriminantPaddedPrefix.paddedPhaseProgram backend 128) final
  clock : (ticks:ℝ) ≤ NLADiscriminantPaddedPrefix.gClock backend n+
    NLAFastComputedPhaseRuntime.costBound 7 Ab A (2*n+1) (n+1) (n+1) n n+10
  selected_index : final.indices 1=j ∧ j ≤ 2*n
  budget_word : final.indices 40519=Ab
  budgets : 1 ≤ Ab ∧ NLADyadicWeightBudget.coordinateBudget (NLAExponentialWeightCoefficientProgram.coefficientInput initial)≤(Ab:ℝ) ∧
    (Ab:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget (NLAExponentialWeightCoefficientProgram.coefficientInput initial) ∧ A ≤ 2*Ab
  dyadic : (∃ eb : ℕ,Ab=2^eb) ∧ ∃ ea : ℕ,A=2^ea
  arena : initial.indices 31 ≤ F
  scalar : (⟨final.registers 4,final.registers 5⟩:ℂ)=(r:ℂ)*z
  radial : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1+1/(500*(2*(n:ℝ)+64*Ab))
  weighted : ∀ w : ℂ,‖w‖=1 →
    (9/10:ℝ)*‖(p-Polynomial.C ((r:ℂ)*w)*q).discr*Complex.exp ((-c)*w)‖ ≤
      ‖(p-Polynomial.C (⟨final.registers 4,final.registers 5⟩:ℂ)*q).discr*Complex.exp ((-c)*z)‖
  node_avoidance : ∀ i : ℕ,i < n →
    ‖p.eval (NLAPolynomialDegree.readComplex initial.memory (initial.indices 120004) i)‖/
      (65536*(n:ℝ)*(2*(n:ℝ)+64*Ab)) ≤
    ‖p.eval (NLAPolynomialDegree.readComplex initial.memory (initial.indices 120004) i)-
      (⟨final.registers 4,final.registers 5⟩:ℂ)*
        q.eval (NLAPolynomialDegree.readComplex initial.memory (initial.indices 120004) i)‖
  memory : ∀ x : ℕ,x < initial.indices 31 ∨ peak n F A ≤ x → final.memory x=initial.memory x
  indices : ∀ i : ℕ,40520 ≤ i → final.indices i=(ready initial).indices i
  reals : ∀ i : ℕ,73 ≤ i → final.registers i=(ready initial).registers i

structure WeightedInputs (n : ℕ) (pPoly qPoly : Polynomial ℂ) (r : ℝ) (c : ℂ) (s : MachineState) : Prop where
  dimension : s.indices 0=n
  radius : s.registers 106180=r
  coefficient_close : ‖NLAExponentialWeightCoefficientProgram.coefficientInput s-c‖≤1/100
  monic : pPoly.Monic
  separable : pPoly.Separable
  degree : pPoly.natDegree=n
  strict : qPoly.natDegree<n
  p_span : s.indices 126150+2*(n+1)≤s.indices 31
  q_span : s.indices 126152+2*(n+1)≤s.indices 31
  nodes_span : s.indices 120004+2*n≤s.indices 31
  p_words : ∀ i : ℕ,i<n+1 → NLAPolynomialDegree.readComplex s.memory (s.indices 126150) i=pPoly.coeff i
  q_words : ∀ i : ℕ,i<n+1 → NLAPolynomialDegree.readComplex s.memory (s.indices 126152) i=qPoly.coeff i

theorem weighted_kernel (backend : UniformBackend) {n : ℕ} (hn : 2≤n)
    {pPoly qPoly : Polynomial ℂ} {r : ℝ} {c : ℂ} {initial : MachineState} (h : WeightedInputs n pPoly qPoly r c initial) :
    ∃ (ticks F Ab A j : ℕ) (final : MachineState) (z : ℂ),
      WeightedKernel backend n pPoly qPoly r c initial final ticks F Ab A j z := by
  obtain ⟨hG,hN,hQ,hCount,hPS,hQS,hNodes,hNWord⟩:=ready_ports initial
  rw [h.dimension] at hG hN hQ hCount hNWord
  have hR : (ready initial).registers 43=r := (ready_radius initial).trans h.radius
  have hClose : ‖NLAExponentialWeightCoefficientProgram.coefficientInput {ready initial with pc:=0}-c‖ ≤ 1/100 := by
    change ‖NLAExponentialWeightCoefficientProgram.coefficientInput (ready initial)-c‖≤1/100
    rw [ready_coefficient];exact h.coefficient_close
  have hPW (i : ℕ) (hi : i < n+1) :
      NLAPolynomialDegree.readComplex ({ready initial with pc:=0}:MachineState).memory (initial.indices 126150) i=
        (pPoly).coeff i := by
    change NLAPolynomialDegree.readComplex (ready initial).memory _ _=_
    rw [ready_memory]
    exact h.p_words i hi
  have hQW (i : ℕ) (hi : i < n+1) :
      NLAPolynomialDegree.readComplex ({ready initial with pc:=0}:MachineState).memory (initial.indices 126152) i=
        (qPoly).coeff i := by
    change NLAPolynomialDegree.readComplex (ready initial).memory _ _=_
    rw [ready_memory]
    exact h.q_words i hi
  obtain ⟨F,Ab,eb,A,ea,t,final,j,z,_,_,hF,hAb,hA,he,hh,ht,hJ,hJBound,hABWord,
      hABpos,hABlower,hABupper,hAupper,hScalar,hRadial,hWeighted,hAvoid,hMem,hIdx,hReal⟩:=
    NLADiscriminantPaddedRuntime.paddedPhaseProgram_with_rate backend 7 n n
      (initial.indices 126150) (initial.indices 126152) (initial.indices 120004) (initial.indices 31)
      (by decide) hn le_rfl (pPoly)
      (qPoly) h.monic h.separable h.degree h.strict
      r c {ready initial with pc:=0} rfl hG hN hQ hCount hPS hQS hNodes hNWord hR hClose
      h.p_span h.q_span h.nodes_span hPW hQW
  change NLADyadicWeightBudget.coordinateBudget (NLAExponentialWeightCoefficientProgram.coefficientInput (ready initial))≤(Ab:ℝ) at hABlower
  change (Ab:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget (NLAExponentialWeightCoefficientProgram.coefficientInput (ready initial)) at hABupper
  rw [ready_coefficient] at hABlower hABupper
  refine ⟨t,F,Ab,A,j,final,z,he,hh,ht,⟨hJ,hJBound⟩,hABWord,⟨hABpos,hABlower,hABupper,hAupper⟩,
    ⟨⟨eb,hAb⟩,⟨ea,hA⟩⟩,hF,hScalar,hRadial,?_,?_,?_,hIdx,hReal⟩
  · exact hWeighted
  · intro i hi
    simpa only [ready_memory] using hAvoid i hi
  · intro x hx
    exact (hMem x hx).trans (congrFun (ready_memory initial) x)

theorem weighted_execution (backend : UniformBackend) {n : ℕ} (hn : 2≤n)
    {pPoly qPoly : Polynomial ℂ} {r : ℝ} {c : ℂ} {initial : MachineState} (h : WeightedInputs n pPoly qPoly r c initial) :
    ∃ (ticks kernelTicks F Ab A j : ℕ) (kernel : MachineState) (z : ℂ),
      execute (NLARootFirstIndividualPhase.program backend) ticks {initial with pc:=0}=
        some {returned kernel with pc:=size backend} ∧
      Halted (NLARootFirstIndividualPhase.program backend) {returned kernel with pc:=size backend} ∧
      (ticks:ℝ) ≤ clock backend n Ab A ∧
      WeightedKernel backend n pPoly qPoly r c initial kernel kernelTicks F Ab A j z := by
  obtain ⟨tk,F,Ab,A,j,kernel,z,hk⟩:=weighted_kernel backend hn h
  have hSetup:=NLANaturalIndexCode.program_correct initialAssignments {initial with pc:=0} rfl
  have hReal:=prepare_real_correct {prepared initial with pc:=0} rfl
  have hFinish:=NLANaturalIndexCode.program_correct finishAssignments {kernel with pc:=0} rfl
  have hPub:=finish_real_correct {finished kernel with pc:=0} rfl
  let ticks:=40+1+(3+1+(tk+1+(27+1+(4+1+0))))
  have trace : ChainExecution (sources backend) {initial with pc:=0} ticks (returned kernel) :=
    .cons _ _ {initial with pc:=0} (prepared initial) (returned kernel) 40 _ hSetup.1 hSetup.2.1
      (.cons _ _ (prepared initial) (ready initial) (returned kernel) 3 _ hReal.1 hReal.2
        (.cons _ _ (ready initial) kernel (returned kernel) tk _ hk.execution hk.halted
          (.cons _ _ kernel (finished kernel) (returned kernel) 27 _ hFinish.1 hFinish.2.1
            (.cons _ [] (finished kernel) (returned kernel) (returned kernel) 4 0
              hPub.1 hPub.2 (.nil (returned kernel))))))
  have he:=NLARootChargedChainEndpoint.chain_executes (sources backend) (size backend)
    (by simp [sources]) {initial with pc:=0} (returned kernel) ticks rfl trace
  refine ⟨ticks,tk,F,Ab,A,j,kernel,z,he,program_halted backend _ rfl,?_,hk⟩
  dsimp only [ticks]
  rw [wrapper_ticks,Nat.cast_add,Nat.cast_ofNat]
  dsimp only [clock]
  linarith only [hk.clock]

end NLARootRecurrentPhase
end
