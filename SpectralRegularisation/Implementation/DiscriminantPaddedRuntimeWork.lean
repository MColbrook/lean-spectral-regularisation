module

public import SpectralRegularisation.Implementation.DiscriminantPaddedPaperCallerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLADiscriminantPaddedRuntime
open DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend NLAPolynomialDegree
open NLADiscriminantPaddedPrefix
open NLAPhaseWeightWords NLAExponentialWeightCoefficientProgram

theorem paddedPhaseProgram_with_rate (backend : UniformBackend) (power n m ps qs nodes B : ℕ)
    (hPower : 0<power) (hn : 2 ≤ n) (hm : m ≤ n) (p q : Polynomial ℂ)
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
      execute (paddedPhaseProgram backend (2^power)) ticks s=some f ∧ Halted (paddedPhaseProgram backend (2^power)) f ∧
      (ticks:ℝ) ≤ gClock backend n+
        NLAFastComputedPhaseRuntime.costBound power Ab A (2*n+1) (n+1) (n+1) m n+10 ∧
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
      (∀ x : ℕ,x<B ∨ max F (NLAFastWeightedPhaseProgram.wholeEnd (2^power) (2*n+1) A (n+1) (n+1) m (2*n) F) ≤ x →
        f.memory x=s.memory x) ∧
      (∀ i : ℕ,40520 ≤ i → f.indices i=s.indices i) ∧ (∀ v : ℕ,73 ≤ v → f.registers v=s.registers v)  := by
  have hk : 2 ≤ (2:ℕ)^power := by
    have h:=Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ power by omega)
    simpa only [pow_one] using h
  obtain ⟨F,Ab,eb,A,ea,t,f,j,z,hKpos,hKB,hF,hAb,hA,he,hh,ht,rest⟩:=
    NLADiscriminantPaddedExecution.paddedPhaseProgram_paper_correct backend (2^power) n m ps qs nodes B hk hn hm p q
      hMonic hSep hDegree hStrict r c s hp hGInput hN hQ hCount hPS hQS hNodes hnWord hr hClose
      hPBefore hQBefore hNodesBefore hPWords hQWords
  refine ⟨F,Ab,eb,A,ea,t,f,j,z,hKpos,hKB,hF,hAb,hA,he,hh,?_,rest⟩
  have hc:=NLAFastComputedPhaseRuntime.wholeClock_bound power Ab eb A (2*n+1) (n+1) (n+1) m n hPower hAb
  linarith only [ht,hc]

theorem paddedPhaseProgram_with_rate_in_caller (before after : Program) (stop : Instruction) (backend : UniformBackend) (power n m ps qs nodes B : ℕ)
    (hPower : 0<power) (hn : 2 ≤ n) (hm : m ≤ n) (p q : Polynomial ℂ)
    (hMonic : p.Monic) (hSep : p.Separable) (hDegree : p.natDegree=n) (hStrict : q.natDegree<n)
    (r : ℝ) (c : ℂ) (s : MachineState) (hp : s.pc=before.length)
    (hGInput : NLABrentKungDiscriminantSetup.Inputs n ps qs B s)
    (hN : s.indices 40400=n+1) (hQ : s.indices 40401=n+1) (hCount : s.indices 40402=m)
    (hPS : s.indices 40404=ps) (hQS : s.indices 40405=qs) (hNodes : s.indices 40406=nodes)
    (hnWord : s.indices 40500=n) (hr : s.registers 43=r) (hClose : ‖coefficientInput s-c‖ ≤ 1/100)
    (hPBefore : ps+2*(n+1) ≤ B) (hQBefore : qs+2*(n+1) ≤ B) (hNodesBefore : nodes+2*m ≤ B)
    (hPWords : ∀ i<n+1,readComplex s.memory ps i=p.coeff i)
    (hQWords : ∀ i<n+1,readComplex s.memory qs i=q.coeff i) :
    ∃ F Ab eb A ea ticks f j z, 0<(2*n+1) ∧ (2*n+1) ≤ 4*n+3 ∧ B ≤ F ∧ Ab=2^eb ∧ A=2^ea ∧
      execute (embedProgram before (paddedPhaseProgram backend (2^power)) after stop) ticks s=some f ∧ (embedProgram before (paddedPhaseProgram backend (2^power)) after stop)[f.pc]?=some stop ∧
      (ticks:ℝ) ≤ gClock backend n+
        NLAFastComputedPhaseRuntime.costBound power Ab A (2*n+1) (n+1) (n+1) m n+10 ∧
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
      (∀ x : ℕ,x<B ∨ max F (NLAFastWeightedPhaseProgram.wholeEnd (2^power) (2*n+1) A (n+1) (n+1) m (2*n) F) ≤ x →
        f.memory x=s.memory x) ∧
      (∀ i : ℕ,40520 ≤ i → f.indices i=s.indices i) ∧ (∀ v : ℕ,73 ≤ v → f.registers v=s.registers v)   := by
  have hk : 2 ≤ (2:ℕ)^power := by
    have h:=Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ power by omega)
    simpa only [pow_one] using h
  obtain ⟨F,Ab,eb,A,ea,t,f,j,z,hKpos,hKB,hF,hAb,hA,he,hh,ht,rest⟩:=
    NLADiscriminantPaddedExecution.paddedPhaseProgram_paper_in_caller before after stop backend (2^power) n m ps qs nodes B hk hn hm p q
      hMonic hSep hDegree hStrict r c s hp hGInput hN hQ hCount hPS hQS hNodes hnWord hr hClose
      hPBefore hQBefore hNodesBefore hPWords hQWords
  refine ⟨F,Ab,eb,A,ea,t,f,j,z,hKpos,hKB,hF,hAb,hA,he,hh,?_,rest⟩
  have hc:=NLAFastComputedPhaseRuntime.wholeClock_bound power Ab eb A (2*n+1) (n+1) (n+1) m n hPower hAb
  linarith only [ht,hc]

theorem exists_fixed_paddedPhase_program (power : ℕ) (hPower : 0<power) :
    ∃ backend : UniformBackend, ∃ code : Program,
      code=paddedPhaseProgram backend (2^power) ∧
      (backend.rank:ℝ)<(backend.radix:ℝ)^backend.exponent ∧
      ∀ (n m ps qs nodes B : ℕ)
    (hn : 2 ≤ n) (hm : m ≤ n) (p q : Polynomial ℂ)
    (hMonic : p.Monic) (hSep : p.Separable) (hDegree : p.natDegree=n) (hStrict : q.natDegree<n)
    (r : ℝ) (c : ℂ) (s : MachineState) (hp : s.pc=0)
    (hGInput : NLABrentKungDiscriminantSetup.Inputs n ps qs B s)
    (hN : s.indices 40400=n+1) (hQ : s.indices 40401=n+1) (hCount : s.indices 40402=m)
    (hPS : s.indices 40404=ps) (hQS : s.indices 40405=qs) (hNodes : s.indices 40406=nodes)
    (hnWord : s.indices 40500=n) (hr : s.registers 43=r) (hClose : ‖coefficientInput s-c‖ ≤ 1/100)
    (hPBefore : ps+2*(n+1) ≤ B) (hQBefore : qs+2*(n+1) ≤ B) (hNodesBefore : nodes+2*m ≤ B)
    (hPWords : ∀ i<n+1,readComplex s.memory ps i=p.coeff i)
    (hQWords : ∀ i<n+1,readComplex s.memory qs i=q.coeff i),
    ∃ F Ab eb A ea ticks f j z, 0<(2*n+1) ∧ (2*n+1) ≤ 4*n+3 ∧ B ≤ F ∧ Ab=2^eb ∧ A=2^ea ∧
      execute code ticks s=some f ∧ Halted code f ∧
      (ticks:ℝ) ≤ gClock backend n+
        NLAFastComputedPhaseRuntime.costBound power Ab A (2*n+1) (n+1) (n+1) m n+10 ∧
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
      (∀ x : ℕ,x<B ∨ max F (NLAFastWeightedPhaseProgram.wholeEnd (2^power) (2*n+1) A (n+1) (n+1) m (2*n) F) ≤ x →
        f.memory x=s.memory x) ∧
      (∀ i : ℕ,40520 ≤ i → f.indices i=s.indices i) ∧ (∀ v : ℕ,73 ≤ v → f.registers v=s.registers v)  := by
  obtain ⟨backend,hGap⟩:=NLABrentKungTraceBackend.exists_backend_with_rank_gap
  refine ⟨backend,paddedPhaseProgram backend (2^power),rfl,hGap,?_⟩
  intro n m ps qs nodes B hn hm p q hMonic hSep hDegree hStrict r c s hp hGInput
    hN hQ hCount hPS hQS hNodes hnWord hr hClose hPBefore hQBefore hNodesBefore hPWords hQWords
  exact paddedPhaseProgram_with_rate backend power n m ps qs nodes B hPower hn hm p q hMonic hSep hDegree hStrict
    r c s hp hGInput hN hQ hCount hPS hQS hNodes hnWord hr hClose hPBefore hQBefore hNodesBefore hPWords hQWords

end NLADiscriminantPaddedRuntime
