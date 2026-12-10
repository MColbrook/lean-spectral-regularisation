module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseExecutionWork

@[expose] public section

/-! Shared zero-coefficient phase call. The kernel, calling convention and
clock proofs are those of RootFirstIndividualPhaseKernelWork and
RootFirstIndividualPhaseExecutionWork, parameterized by their physical inputs. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalPhase
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAExternalUniformMatrixBackend NLARootFirstIndividualPhase

structure Inputs (n : ℕ) (pPoly qPoly : Polynomial ℂ) (r : ℝ) (s : MachineState) : Prop where
  dimension : s.indices 0=n
  radius : s.registers 106180=r
  coefficient_zero : NLAExponentialWeightCoefficientProgram.coefficientInput s=0
  monic : pPoly.Monic
  separable : pPoly.Separable
  degree : pPoly.natDegree=n
  strict : qPoly.natDegree<n
  p_span : s.indices 126150+2*(n+1)≤s.indices 31
  q_span : s.indices 126152+2*(n+1)≤s.indices 31
  nodes_span : s.indices 120004+2*n≤s.indices 31
  p_words : ∀ i : ℕ,i<n+1 → NLAPolynomialDegree.readComplex s.memory (s.indices 126150) i=pPoly.coeff i
  q_words : ∀ i : ℕ,i<n+1 → NLAPolynomialDegree.readComplex s.memory (s.indices 126152) i=qPoly.coeff i

theorem generic_kernel (backend : UniformBackend) {n : ℕ} (hn : 2≤n)
    {pPoly qPoly : Polynomial ℂ} {r : ℝ} {initial : MachineState} (h : Inputs n pPoly qPoly r initial) :
    ∃ (ticks F Ab A j : ℕ) (final : MachineState) (z : ℂ),
      Kernel backend n pPoly qPoly r initial final ticks F Ab A j z := by
  obtain ⟨hG,hN,hQ,hCount,hPS,hQS,hNodes,hNWord⟩:=ready_ports initial
  rw [h.dimension] at hG hN hQ hCount hNWord
  have hR : (ready initial).registers 43=r := (ready_radius initial).trans h.radius
  have hZero : NLAExponentialWeightCoefficientProgram.coefficientInput {ready initial with pc:=0}=0 :=
    (ready_coefficient initial).trans h.coefficient_zero
  have hClose : ‖NLAExponentialWeightCoefficientProgram.coefficientInput {ready initial with pc:=0}-(0:ℂ)‖ ≤ 1/100 := by
    rw [hZero]
    norm_num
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
      hABpos,_,hABupper,hAupper,hScalar,hRadial,hWeighted,hAvoid,hMem,hIdx,hReal⟩:=
    NLADiscriminantPaddedRuntime.paddedPhaseProgram_with_rate backend 7 n n
      (initial.indices 126150) (initial.indices 126152) (initial.indices 120004) (initial.indices 31)
      (by decide) hn le_rfl (pPoly)
      (qPoly) h.monic h.separable h.degree h.strict
      r 0 {ready initial with pc:=0} rfl hG hN hQ hCount hPS hQS hNodes hNWord hR hClose
      h.p_span h.q_span h.nodes_span hPW hQW
  have hAB : Ab ≤ 2 := by
    rw [hZero] at hABupper
    simp only [NLADyadicWeightBudget.coordinateBudget,Complex.zero_re,Complex.zero_im,abs_zero,add_zero,mul_one] at hABupper
    exact_mod_cast hABupper
  refine ⟨t,F,Ab,A,j,final,z,he,hh,ht,⟨hJ,hJBound⟩,hABWord,⟨hABpos,hAB,hAupper⟩,
    ⟨⟨eb,hAb⟩,⟨ea,hA⟩⟩,hF,hScalar,hRadial,?_,?_,?_,hIdx,hReal⟩
  · simpa only [neg_zero] using hWeighted
  · intro i hi
    simpa only [ready_memory] using hAvoid i hi
  · intro x hx
    exact (hMem x hx).trans (congrFun (ready_memory initial) x)

theorem generic_execution (backend : UniformBackend) {n : ℕ} (hn : 2≤n)
    {pPoly qPoly : Polynomial ℂ} {r : ℝ} {initial : MachineState} (h : Inputs n pPoly qPoly r initial) :
    ∃ (ticks kernelTicks F Ab A j : ℕ) (kernel : MachineState) (z : ℂ),
      execute (NLARootFirstIndividualPhase.program backend) ticks {initial with pc:=0}=
        some {returned kernel with pc:=size backend} ∧
      Halted (NLARootFirstIndividualPhase.program backend) {returned kernel with pc:=size backend} ∧
      (ticks:ℝ) ≤ clock backend n Ab A ∧
      Kernel backend n pPoly qPoly r initial kernel kernelTicks F Ab A j z := by
  obtain ⟨tk,F,Ab,A,j,kernel,z,hk⟩:=generic_kernel backend hn h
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

end NLARootTerminalPhase
end
