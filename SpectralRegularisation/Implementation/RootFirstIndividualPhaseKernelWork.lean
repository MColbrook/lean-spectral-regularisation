module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseSetupWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseMathWork

@[expose] public section

/-! The actual existing padded producer constructs g from p/q and then
executes weighted selection. The first-step true coefficient is exactly0.
The pole inequality below is retained honestly; when P(lambda)=0 it alone
does not prove disjointness. That later consumer needs Q(lambda) nonzero. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPhase
open DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend

structure Kernel (backend : UniformBackend) (n : ℕ) (p q : Polynomial ℂ)
    (r : ℝ) (initial final : MachineState) (ticks F Ab A j : ℕ) (z : ℂ) : Prop where
  execution : execute (NLADiscriminantPaddedPrefix.paddedPhaseProgram backend 128)
    ticks {ready initial with pc:=0}=some final
  halted : Halted (NLADiscriminantPaddedPrefix.paddedPhaseProgram backend 128) final
  clock : (ticks:ℝ) ≤ NLADiscriminantPaddedPrefix.gClock backend n+
    NLAFastComputedPhaseRuntime.costBound 7 Ab A (2*n+1) (n+1) (n+1) n n+10
  selected_index : final.indices 1=j ∧ j ≤ 2*n
  budget_word : final.indices 40519=Ab
  budgets : 1 ≤ Ab ∧ Ab ≤ 2 ∧ A ≤ 2*Ab
  dyadic : (∃ eb : ℕ,Ab=2^eb) ∧ ∃ ea : ℕ,A=2^ea
  arena : initial.indices 31 ≤ F
  scalar : (⟨final.registers 4,final.registers 5⟩:ℂ)=(r:ℂ)*z
  radial : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1+1/(500*(2*(n:ℝ)+64*Ab))
  weighted : ∀ w : ℂ,‖w‖=1 →
    (9/10:ℝ)*‖(p-Polynomial.C ((r:ℂ)*w)*q).discr*Complex.exp ((0:ℂ)*w)‖ ≤
      ‖(p-Polynomial.C (⟨final.registers 4,final.registers 5⟩:ℂ)*q).discr*Complex.exp ((0:ℂ)*z)‖
  node_avoidance : ∀ i : ℕ,i < n →
    ‖p.eval (NLAPolynomialDegree.readComplex initial.memory (initial.indices 120004) i)‖/
      (65536*(n:ℝ)*(2*(n:ℝ)+64*Ab)) ≤
    ‖p.eval (NLAPolynomialDegree.readComplex initial.memory (initial.indices 120004) i)-
      (⟨final.registers 4,final.registers 5⟩:ℂ)*
        q.eval (NLAPolynomialDegree.readComplex initial.memory (initial.indices 120004) i)‖
  memory : ∀ x : ℕ,x < initial.indices 31 ∨ peak n F A ≤ x → final.memory x=initial.memory x
  indices : ∀ i : ℕ,40520 ≤ i → final.indices i=(ready initial).indices i
  reals : ∀ i : ℕ,73 ≤ i → final.registers i=(ready initial).registers i

theorem actual_kernel (backend : UniformBackend)
    (n : ℕ) (A0 : CMatrix n) (delta : ℝ) (seedProgram : Program)
    (p : NLARootLocalStagePotential.Parameters) (selected directions pencilInput initial : MachineState) (directionTicks : ℕ)
    (h : NLARootFirstIndividualPencil.Result n A0 delta seedProgram p selected directions pencilInput initial directionTicks) :
    ∃ (ticks F Ab A j : ℕ) (final : MachineState) (z : ℂ),
      Kernel backend n (NLARootFirstIndividualPencil.P n pencilInput)
        (NLARootFirstIndividualPencil.Q n pencilInput) p.radius initial final ticks F Ab A j z := by
  have hn : 2 ≤ n := h.parameters.1 ▸ p.order
  obtain ⟨hG,hN,hQ,hCount,hPS,hQS,hNodes,hNWord⟩:=ready_ports initial
  rw [h.dimension] at hG hN hQ hCount hNWord
  have hR : (ready initial).registers 43=p.radius := (ready_radius initial).trans h.parameters.2.2.2.2.symm
  have hZero : NLAExponentialWeightCoefficientProgram.coefficientInput {ready initial with pc:=0}=0 :=
    (ready_coefficient initial).trans h.coefficient_zero
  have hClose : ‖NLAExponentialWeightCoefficientProgram.coefficientInput {ready initial with pc:=0}-(0:ℂ)‖ ≤ 1/100 := by
    rw [hZero]
    norm_num
  have hPW (i : ℕ) (hi : i < n+1) :
      NLAPolynomialDegree.readComplex ({ready initial with pc:=0}:MachineState).memory (initial.indices 126150) i=
        (NLARootFirstIndividualPencil.P n pencilInput).coeff i := by
    change NLAPolynomialDegree.readComplex (ready initial).memory _ _=_
    rw [ready_memory]
    exact h.p_words i hi
  have hQW (i : ℕ) (hi : i < n+1) :
      NLAPolynomialDegree.readComplex ({ready initial with pc:=0}:MachineState).memory (initial.indices 126152) i=
        (NLARootFirstIndividualPencil.Q n pencilInput).coeff i := by
    change NLAPolynomialDegree.readComplex (ready initial).memory _ _=_
    rw [ready_memory]
    exact h.q_words i hi
  obtain ⟨F,Ab,eb,A,ea,t,final,j,z,_,_,hF,hAb,hA,he,hh,ht,hJ,hJBound,hABWord,
      hABpos,_,hABupper,hAupper,hScalar,hRadial,hWeighted,hAvoid,hMem,hIdx,hReal⟩:=
    NLADiscriminantPaddedRuntime.paddedPhaseProgram_with_rate backend 7 n n
      (initial.indices 126150) (initial.indices 126152) (initial.indices 120004) (initial.indices 31)
      (by decide) hn le_rfl (NLARootFirstIndividualPencil.P n pencilInput)
      (NLARootFirstIndividualPencil.Q n pencilInput) h.monic h.separable h.degree h.strict
      p.radius 0 {ready initial with pc:=0} rfl hG hN hQ hCount hPS hQS hNodes hNWord hR hClose
      h.p_span h.q_span h.reference.nodes_span hPW hQW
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

end NLARootFirstIndividualPhase
end
