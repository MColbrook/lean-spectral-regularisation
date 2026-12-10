module

public import SpectralRegularisation.Implementation.RootSeedKrylovKernelWork
public import SpectralRegularisation.Implementation.ComplexConstantFillWork
public import SpectralRegularisation.Implementation.PolynomialReverseMachineWork203502Dependency

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedToeplitzMachine
open DeterministicSpectralRegularisation NLAPolynomialDegree NLARootSeedKrylovMachine

def tablePolynomial (N source : ℕ) (memory : ℕ → ℝ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range N, Polynomial.monomial i (readComplex memory source i)

theorem tablePolynomial_coeff (N source : ℕ) (memory : ℕ → ℝ) (i : ℕ) (hi : i < N) :
    (tablePolynomial N source memory).coeff i=readComplex memory source i :=by
  classical
  simp [tablePolynomial,Polynomial.coeff_monomial,hi]

theorem reverse_kernel (N source target : ℕ) (hSep : source+2*N ≤ target)
    (s : MachineState) (hpc : s.pc=0)
    (hN : s.indices 0=N) (hSource : s.indices 15=source) (hTarget : s.indices 16=target) :
    ∃f, execute NLAPolynomialReverseMachine.reverseProgram (11*N+7) s=some f ∧
      Halted NLAPolynomialReverseMachine.reverseProgram f ∧
      (∀j < N, readComplex f.memory target j=readComplex s.memory source (N-1-j)) ∧
      SpanFrame s f target N ∧ KernelFrame s f :=by
  have hDisjoint : Disjoint (Set.Ico source (source+2*N)) (Set.Ico target (target+2*N)) :=by
    apply Set.disjoint_left.2
    intro addr ha hb
    have ha':=ha.2
    have hb':=hb.1
    omega
  obtain ⟨f,he,hh,hpf,ho⟩:=
    NLAPolynomialReverseMachine.reverseProgram_correct N source target
      (tablePolynomial N source s.memory) s hDisjoint hpc hN hSource hTarget
      (fun i hi => (tablePolynomial_coeff N source s.memory i hi).symm)
  refine ⟨f,he,hh,?_,ho.memory,⟨?_,?_⟩⟩
  · intro j hj
    calc
      readComplex f.memory target j=
          (NLANewtonReciprocal.truncate N
            (Polynomial.reflect (N-1) (tablePolynomial N source s.memory))).coeff j :=
        ho.coefficients j hj
      _=(tablePolynomial N source s.memory).coeff (N-1-j) :=by
        rw [NLANewtonReciprocal.truncate_coeff_below _ _ _ hj,
          Polynomial.coeff_reflect,Polynomial.revAt_le (by omega)]
      _=readComplex s.memory source (N-1-j) :=
        tablePolynomial_coeff N source s.memory (N-1-j) (by omega)
  · intro i hi
    exact ho.indices i (by omega)
  · intro r hr
    exact ho.registers r (by omega)

theorem zero_kernel (N target : ℕ) (s : MachineState) (hpc : s.pc=0)
    (hN : s.indices 0=N) (hTarget : s.indices 16=target)
    (hValue : (⟨s.registers 8,s.registers 9⟩:ℂ)=0) :
    ∃f, execute NLAComplexConstantFill.fillProgram (6*N+4) s=some f ∧
      Halted NLAComplexConstantFill.fillProgram f ∧
      (∀j < N,readComplex f.memory target j=0) ∧
      SpanFrame s f target N ∧ KernelFrame s f :=by
  obtain ⟨f,he,hh,hpf,hw,hm,hi,hr,h0,h16,h1,h3⟩:=
    NLAComplexConstantFill.fillProgram_correct N target 0 s hpc hN hTarget hValue
  exact ⟨f,he,hh,hw,hm,⟨fun i hik => hi i (by omega),fun r hrk => congrFun hr r⟩⟩

end NLARootSeedToeplitzMachine
end
