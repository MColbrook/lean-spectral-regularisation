module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterArgumentsWork

@[expose] public section

/-! Actual positive outer-loop branch from the saved ordinary pair. It
recomputes the closed raw continuation at the frontier left by the probe;
the extra computation is included in the later whole-loop charge. -/
noncomputable section
namespace NLAPolynomialFullGcdOuterContinue
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAPolynomialFullGcdOuterProgram NLAPolynomialFullGcdOuterArguments
open NLAPolynomialFullGcdStep NLAPolynomialHalfGcdAlgebra
open NLAPolynomialHalfGcdRawFrontAllocation NLAPolynomialFullGcdHalfRoundRate
open NLAPolynomialHalfGcdProductGrowth
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)

def continueProgram (power : ℕ) : Program := sequence (program probeAssignments)
  (sequence (NLAPolynomialFullGcdRawContinuationProgram.continuedProgram power)
    (program nonbaseCacheAssignments))

theorem continueProgram_correct (power N M sourceF sourceG arena : ℕ) (hPower : 0 < power)
    (f g : Polynomial ℂ) (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) (hD : (halfPair f g).2 ≠ 0)
    (initial : MachineState) (hpc : initial.pc=0) (hZero : initial.indices 15040=0)
    (hN : initial.indices 15010=N) (hM : initial.indices 15011=M)
    (hF : initial.indices 15012=sourceF) (hG : initial.indices 15013=sourceG)
    (hA : initial.indices 15014=arena)
    (hFBefore : sourceF+2*N ≤ arena) (hGBefore : sourceG+2*M ≤ arena)
    (hFWords : ∀ i < N,readComplex initial.memory sourceF i=f.coeff i)
    (hGWords : ∀ i < M,readComplex initial.memory sourceG i=g.coeff i) :
    let P:=f.natDegree+1
    let C:=(halfPair f g).1
    let D:=(halfPair f g).2
    ∃ ticks final,execute (continueProgram power) ticks initial=some final ∧ Halted (continueProgram power) final ∧
      final.indices 15010=D.natDegree+1 ∧ final.indices 15011=C.natDegree+1 ∧
      final.indices 15010 ≤ P/2 ∧ final.indices 15011 ≤ P ∧
      arena ≤ final.indices 15014 ∧
      final.indices 15012+2*final.indices 15010 ≤ final.indices 15014 ∧
      final.indices 15013+2*final.indices 15011 ≤ final.indices 15014 ∧
      final.indices 15024+8*final.indices 15025=final.indices 15014 ∧
      final.indices 15025=N+M ∧
      (∀ i < D.natDegree+1,readComplex final.memory (final.indices 15012) i=D.coeff i) ∧
      (∀ i < C.natDegree+1,readComplex final.memory (final.indices 15013) i=(C%D).coeff i) ∧
      TransformWords final.memory (final.indices 15024) (final.indices 15025) (continuedTransform f g) ∧
      (∀ r < 4,(NLAPolynomialMatrixJoin.entry (continuedTransform f g) r).degree < (final.indices 15025 : WithBot ℕ)) ∧
      word final 64 65=word initial 64 65*(NLAPolynomialResultantPrefix.prefixWeight (P/2) f g*
        ((-1)^(C.natDegree*D.natDegree)*D.leadingCoeff^C.natDegree/C.leadingCoeff^D.natDegree)) ∧
      (∀ x, x < arena ∨ final.indices 15014 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i, 15000 ≤ i → i≠15010 → i≠15011 → i≠15012 → i≠15013 → i≠15014 → i≠15024 → i≠15025 →
        final.indices i=initial.indices i) ∧
      (∀ i, 70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ halfRoundRateConstant power*((Nat.clog 2 (N+M+1) : ℝ)+1)^2*
        ((N+M : ℕ) : ℝ)^exponent power+
        (NLAPolynomialFullGcdNonbaseProgram.nonbaseClock (2^power) (N+M) (C.natDegree+1) (D.natDegree+1) : ℝ)+17 := by
  let ready:=run probeAssignments initial
  have vals : ready.indices 2000=initial.indices 15010 ∧ ready.indices 2001=initial.indices 15011 ∧
      ready.indices 2002=initial.indices 15012 ∧ ready.indices 2003=initial.indices 15013 ∧
      ready.indices 2004=initial.indices 15014 := probe_values initial hZero
  obtain ⟨tc,v,ec,hc,nV,mV,bnV,bmV,dV,rV,endV,matV,tV,dWords,rWords,tWords,tSupport,
    globalV,memV,ixV,regV,costV⟩:=
    NLAPolynomialFullGcdRawContinuationExecution.continuedProgram_correct power N M sourceF sourceG arena
      hPower f g hf hg hNonzero hOrder hD {ready with pc:=0} rfl
      (vals.1.trans hN) (vals.2.1.trans hM) (vals.2.2.1.trans hF) (vals.2.2.2.1.trans hG)
      (vals.2.2.2.2.trans hA) hFBefore hGBefore
      (by simpa only [show ready.memory=initial.memory from run_memory _ _] using hFWords)
      (by simpa only [show ready.memory=initial.memory from run_memory _ _] using hGWords)
  have vZero : v.indices 15040=0 := (ixV _ (by decide)).trans
    ((probe_index_frame initial _ (by decide)).trans hZero)
  let out:=run nonbaseCacheAssignments {v with pc:=0}
  have output : out.indices 15010=v.indices 0 ∧ out.indices 15011=v.indices 1 ∧
      out.indices 15012=v.indices 15 ∧ out.indices 15013=v.indices 16 ∧
      out.indices 15024=v.indices 18 ∧ out.indices 15025=v.indices 19 ∧
      out.indices 15014=v.indices 17 := nonbase_cache_values {v with pc:=0} vZero
  obtain ⟨eo,ho,_⟩:=program_correct nonbaseCacheAssignments {v with pc:=0} rfl
  have middle:=sequence_execute (NLAPolynomialFullGcdRawContinuationProgram.continuedProgram power)
    (program nonbaseCacheAssignments) tc nonbaseCacheAssignments.length {ready with pc:=0} v out ec hc eo ho
  obtain ⟨er,hr,_⟩:=program_correct probeAssignments initial hpc
  have all:=sequence_execute (program probeAssignments)
    (sequence (NLAPolynomialFullGcdRawContinuationProgram.continuedProgram power) (program nonbaseCacheAssignments))
    probeAssignments.length (tc+1+nonbaseCacheAssignments.length) initial ready _ er hr middle.1 middle.2
  dsimp only
  refine ⟨probeAssignments.length+1+(tc+1+nonbaseCacheAssignments.length),_,all.1,all.2,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp only [relocateState]
  · exact output.1.trans nV
  · exact output.2.1.trans mV
  · exact output.1.trans_le bnV
  · exact output.2.1.trans_le bmV
  · rw [output.2.2.2.2.2.2,endV]
    omega
  · rw [output.2.2.1,output.1,output.2.2.2.2.2.2,dV,nV,endV]
    omega
  · rw [output.2.2.2.1,output.2.1,output.2.2.2.2.2.2,rV,mV,endV]
    omega
  · rw [output.2.2.2.2.1,output.2.2.2.2.2.1,output.2.2.2.2.2.2,matV,tV,endV]
  · exact output.2.2.2.2.2.1.trans tV
  · intro i hi
    change readComplex v.memory (out.indices 15012) i=_
    rw [output.2.2.1]
    exact dWords i hi
  · intro i hi
    change readComplex v.memory (out.indices 15013) i=_
    rw [output.2.2.2.1]
    exact rWords i hi
  · change TransformWords v.memory (out.indices 15024) (out.indices 15025) _
    simpa only [output.2.2.2.2.1,output.2.2.2.2.2.1,matV,tV] using tWords
  · simpa only [output.2.2.2.2.2.1,tV] using tSupport
  · change word out 64 65=_
    have original : word {ready with pc:=0} 64 65=word initial 64 65 :=
      congrArg (fun regs=>Complex.mk (regs 64) (regs 65)) (run_reals probeAssignments initial)
    have cached : word out 64 65=word v 64 65 :=
      congrArg (fun regs=>Complex.mk (regs 64) (regs 65)) (run_reals nonbaseCacheAssignments {v with pc:=0})
    simpa only [original,cached] using globalV
  · intro x hx
    exact (congrFun (run_memory nonbaseCacheAssignments {v with pc:=0}) x).trans
      ((memV x (by simpa only [output.2.2.2.2.2.2,endV] using hx)).trans
        (congrFun (run_memory probeAssignments initial) x))
  · intro i hi h10 h11 h12 h13 h14 h24 h25
    have cache : out.indices i=v.indices i := by
      apply run_index_outside
      simp [nonbaseCacheAssignments,destination,h10,h11,h12,h13,h14,h24,h25]
    exact cache.trans ((ixV i (by omega)).trans (probe_index_frame initial i hi))
  · intro i hi
    exact (congrFun (run_reals nonbaseCacheAssignments {v with pc:=0}) i).trans
      ((regV i hi).trans (congrFun (run_reals probeAssignments initial) i))
  · norm_num only [probeAssignments,nonbaseCacheAssignments,List.length_cons,List.length_nil,
      Nat.cast_add,Nat.cast_ofNat] at costV ⊢
    linarith

end NLAPolynomialFullGcdOuterContinue
end
