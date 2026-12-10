module

public import SpectralRegularisation.Implementation.PolynomialFullGcdMonicRootWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterFastRootWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdMonicRateWork

@[expose] public section

/-! One fixed ordinary-input gcd/Bezout program. The whole outer recursion,
fresh copies and normalization are actually executed; no transform, gcd,
leading coefficient, Bezout rows, capacity or successful trace is supplied. -/
noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialFullGcdMonicFastRoot
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra NLAPolynomialFirstReturn
open NLAPolynomialFullGcdPreparedMonicResult NLAPolynomialFullGcdMonicAlgebra
open NLAComplexPolynomialScale
open NLAPolynomialFullGcdMonicRoot (monicGcdProgram)
open NLAPolynomialFullGcdOuterRate NLAPolynomialFullGcdMonicRate NLAPolynomialHalfGcdProductGrowth

theorem monicGcdProgram_with_rate (power N M sourceF sourceG arena : ℕ) (hPower : 0 < power)
    (f g : Polynomial ℂ) (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f≠0) (hOrder : g.natDegree ≤ f.natDegree)
    (initial : MachineState) (hpc : initial.pc=0)
    (hN : initial.indices 2000=N) (hM : initial.indices 2001=M)
    (hF : initial.indices 2002=sourceF) (hG : initial.indices 2003=sourceG) (hA : initial.indices 2004=arena)
    (hFBefore : sourceF+2*N ≤ arena) (hGBefore : sourceG+2*M ≤ arena)
    (hFWords : ∀ i < N,readComplex initial.memory sourceF i=f.coeff i)
    (hGWords : ∀ i < M,readComplex initial.memory sourceG i=g.coeff i) :
    let T:=partialTransform 0 f g
    let c:=(act T f g).1.leadingCoeff
    ∃ ticks final,execute (monicGcdProgram power) ticks initial=some final ∧ Halted (monicGcdProgram power) final ∧
      final.indices 0=(gcd f g).natDegree+1 ∧ final.indices 1=(gcd f g).natDegree ∧
      final.indices 17=2*(N+M) ∧
      (∀ i < final.indices 0,readComplex final.memory (final.indices 15) i=(gcd f g).coeff i) ∧
      (∀ i < final.indices 17,readComplex final.memory (final.indices 16) i=(scaledPolynomial T.a c).coeff i) ∧
      (∀ i < final.indices 17,readComplex final.memory (final.indices 19) i=(scaledPolynomial T.b c).coeff i) ∧
      (scaledPolynomial T.a c).degree < (final.indices 17 : WithBot ℕ) ∧
      (scaledPolynomial T.b c).degree < (final.indices 17 : WithBot ℕ) ∧
      scaledPolynomial T.a c*f+scaledPolynomial T.b c*g=gcd f g ∧
      final.indices 16=final.indices 15+2*final.indices 17 ∧
      final.indices 19=final.indices 15+4*final.indices 17 ∧
      final.indices 18=final.indices 15+6*final.indices 17 ∧ arena ≤ final.indices 15 ∧
      NLAResultantScalarFactorMachine.word final 64 65=NLAPolynomialResultantPrefix.prefixWeight 0 f g ∧
      (∀ x,x < arena ∨ final.indices 18 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,16020 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks:ℝ) ≤ monicClockConstant power*((Nat.clog 2 (2*(N+M)+1):ℝ)+1)^3*
        ((2*(N+M):ℕ):ℝ)^exponent power := by
  dsimp only
  let T:=partialTransform 0 f g
  let Cpoly:=(act T f g).1
  obtain ⟨tr,u,er,sr,un,u1,ucap,hC,cWords,tWords,tDeg,cSep,tEnd,frontPos,weight,mem,ix,reg,rootCost⟩:=
    NLAPolynomialFullGcdOuterFastRoot.rootProgram_with_rate power N M sourceF sourceG arena hPower f g hf hg hNonzero hOrder
      initial hpc hN hM hF hG hA hFBefore hGBefore hFWords hGWords
  have cDegree : Cpoly.natDegree ≤ f.natDegree:=NLAPolynomialHalfGcdBounds.partial_first_natDegree_le 0 f g hOrder
  have fDegree : f.natDegree < N := by
    rw [Polynomial.degree_eq_natDegree hNonzero] at hf
    exact WithBot.coe_lt_coe.mp hf
  have cCount : Cpoly.natDegree+1 ≤ u.indices 17 := by rw [ucap];omega
  have wordsA : ∀ i < u.indices 17,readComplex u.memory (u.indices 16) i=T.a.coeff i:=tWords.1
  have wordsB : ∀ i < u.indices 17,readComplex u.memory (u.indices 16+2*u.indices 17) i=T.b.coeff i:=tWords.2.1
  have degA : T.a.degree < (u.indices 17 : WithBot ℕ):=tDeg 0 (by decide)
  have degB : T.b.degree < (u.indices 17 : WithBot ℕ):=tDeg 1 (by decide)
  obtain ⟨tn,v,en,sn,vn,vd,vc,va,vk,vf,vb,vl,wc,wa,wb,vm,vi,vr,cost⟩:=
    preparedMonicResultProgram_correct (Cpoly.natDegree+1) (u.indices 17) (u.indices 15) (u.indices 16) (u.indices 18)
      Cpoly T.a T.b hC rfl cCount degA degB (by omega) (by omega) {u with pc:=0} rfl un rfl rfl rfl rfl cWords wordsA wordsB
  have whole:=sequence_execute (NLAPolynomialFullGcdOuterControl.rootProgram power) preparedMonicResultProgram
    tr tn initial u v er sr en sn
  have gcdEq : scaledPolynomial Cpoly Cpoly.leadingCoeff=gcd f g:=completed_monic_eq_gcd f g hNonzero
  have gcdDeg : Cpoly.natDegree=(gcd f g).natDegree:=completed_degree_eq_gcd f g hNonzero
  refine ⟨tr+1+tn,relocateState (NLAPolynomialFullGcdOuterControl.rootProgram power).length v,whole.1,whole.2,
    ?_,?_,vk.trans ucap,?_,?_,?_,?_,?_,completed_bezout f g hNonzero,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact vn.trans (congrArg (·+1) gcdDeg)
  · exact vd.trans gcdDeg
  · intro i hi
    change readComplex v.memory (v.indices 15) i=(gcd f g).coeff i
    rw [vc]
    rw [←gcdEq]
    change i < v.indices 0 at hi
    exact wc i (by rw [vn] at hi;exact hi)
  · simpa only [relocateState,va,vk] using wa
  · simpa only [relocateState,vb,vk] using wb
  · change (scaledPolynomial T.a Cpoly.leadingCoeff).degree < (v.indices 17 : WithBot ℕ)
    rw [vk]
    exact scaledPolynomial_degree T.a Cpoly.leadingCoeff _ degA
  · change (scaledPolynomial T.b Cpoly.leadingCoeff).degree < (v.indices 17 : WithBot ℕ)
    rw [vk]
    exact scaledPolynomial_degree T.b Cpoly.leadingCoeff _ degB
  · change v.indices 16=v.indices 15+2*v.indices 17
    rw [va,vc,vk]
  · change v.indices 19=v.indices 15+4*v.indices 17
    rw [vb,vc,vk]
  · change v.indices 18=v.indices 15+6*v.indices 17
    rw [vf,vc,vk]
  · change arena ≤ v.indices 15
    rw [vc]
    omega
  · change NLAResultantScalarFactorMachine.word v 64 65=NLAPolynomialResultantPrefix.prefixWeight 0 f g
    simpa only [NLAResultantScalarFactorMachine.word,vr 64 (by decide),vr 65 (by decide)] using weight
  · intro x hx
    change v.memory x=initial.memory x
    change x < arena ∨ v.indices 18 ≤ x at hx
    rw [vf] at hx
    exact (vm x (by omega)).trans (mem x (by omega))
  · intro i hi
    exact (vi i hi).trans (ix i (by omega))
  · intro i hi
    exact (vr i (by omega)).trans (reg i hi)

  · have hs : 0 < N+M := by omega
    have hCount : Cpoly.natDegree+1 ≤ N+M := by omega
    have costFront : (tn:ℝ) ≤ ((30*(Cpoly.natDegree+1)+93*(2*(N+M))+186:ℕ):ℝ) := by
      exact_mod_cast (by simpa only [ucap] using cost)
    have absorbed:=frontend_absorbed power (N+M) (Cpoly.natDegree+1) hs hCount
    simp only [Nat.cast_add,Nat.cast_one]
    push_cast at costFront absorbed rootCost ⊢
    linarith only [rootCost,costFront,absorbed]

end NLAPolynomialFullGcdMonicFastRoot
end
