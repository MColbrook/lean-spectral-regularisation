module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterArgumentsWork

@[expose] public section

/-! The outer loop's genuine stopping test. It runs the ordinary half-round,
discovers the second count, and saves that computed count as the branch flag.
No Boolean stopping certificate, transform or prepared half-pair is supplied. -/
noncomputable section
namespace NLAPolynomialFullGcdOuterProbe
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAPolynomialFullGcdOuterProgram NLAPolynomialFullGcdOuterArguments
open NLAPolynomialFullGcdStep NLAPolynomialHalfGcdAlgebra
open NLAPolynomialHalfGcdRawFrontAllocation NLAPolynomialFullGcdHalfRoundRate
open NLAPolynomialHalfGcdProductGrowth
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)

def probeProgram (power : ℕ) : Program := sequence (program probeAssignments)
  (sequence (NLAPolynomialFullGcdHalfRoundProgram.halfRoundProgram power)
    (program probeCacheAssignments))

theorem probeProgram_correct (power N M sourceF sourceG arena : ℕ) (hPower : 0 < power)
    (f g : Polynomial ℂ) (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree)
    (initial : MachineState) (hpc : initial.pc=0) (hZero : initial.indices 15040=0)
    (hN : initial.indices 15010=N) (hM : initial.indices 15011=M)
    (hF : initial.indices 15012=sourceF) (hG : initial.indices 15013=sourceG)
    (hA : initial.indices 15014=arena)
    (hFBefore : sourceF+2*N ≤ arena) (hGBefore : sourceG+2*M ≤ arena)
    (hFWords : ∀ i < N,readComplex initial.memory sourceF i=f.coeff i)
    (hGWords : ∀ i < M,readComplex initial.memory sourceG i=g.coeff i) :
    let P:=f.natDegree+1
    let E:=arena+allocatedBound (2^power) N M f+39*P
    let stride:=(4+67*(2^power))*P
    let C:=(halfPair f g).1
    let D:=(halfPair f g).2
    ∃ ticks final,execute (probeProgram power) ticks initial=some final ∧ Halted (probeProgram power) final ∧
      final.indices 15020=C.natDegree+1 ∧ final.indices 15020 ≤ P ∧
      final.indices 15021=E+12*P ∧
      final.indices 15022=(if D=0 then 0 else D.natDegree+1) ∧ final.indices 15022 ≤ P/2 ∧
      final.indices 15014=E+12*P+4*stride ∧
      0 < final.indices 15025 ∧ final.indices 15025 ≤ P ∧
      final.indices 15024+8*final.indices 15025 ≤ E ∧
      (∀ i < C.natDegree+1,readComplex final.memory (final.indices 15021) i=C.coeff i) ∧
      TransformWords final.memory (final.indices 15024) (final.indices 15025) (halfTransform f g) ∧
      (∀ r < 4,(NLAPolynomialMatrixJoin.entry (halfTransform f g) r).degree < (final.indices 15025 : WithBot ℕ)) ∧
      word final 48 49=NLAPolynomialResultantPrefix.prefixWeight (P/2) f g ∧
      word final 64 65=word initial 64 65 ∧
      (∀ x, x < arena ∨ final.indices 15014 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i, 15000 ≤ i → i≠15014 → i≠15020 → i≠15021 → i≠15022 → i≠15024 → i≠15025 →
        final.indices i=initial.indices i) ∧
      (∀ i, 54 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ halfRoundRateConstant power*((Nat.clog 2 (N+M+1) : ℝ)+1)^2*
        ((N+M : ℕ) : ℝ)^exponent power+13 := by
  let ready:=run probeAssignments initial
  have vals : ready.indices 2000=initial.indices 15010 ∧ ready.indices 2001=initial.indices 15011 ∧
      ready.indices 2002=initial.indices 15012 ∧ ready.indices 2003=initial.indices 15013 ∧
      ready.indices 2004=initial.indices 15014 := probe_values initial hZero
  obtain ⟨th,v,eh,hh,nH,mH,bnH,bmH,cH,dH,endH,cWords,dWords,tPos,tLE,tBefore,tWords,
    tSupport,halfWeight,detHalf,memH,ixH,regH,costH⟩:=
    NLAPolynomialFullGcdHalfRoundFast.halfRoundProgram_fast_correct power N M sourceF sourceG arena
      hPower f g hf hg hNonzero hOrder {ready with pc:=0} rfl
      (vals.1.trans hN) (vals.2.1.trans hM) (vals.2.2.1.trans hF) (vals.2.2.2.1.trans hG)
      (vals.2.2.2.2.trans hA) hFBefore hGBefore
      (by simpa only [show ready.memory=initial.memory from run_memory _ _] using hFWords)
      (by simpa only [show ready.memory=initial.memory from run_memory _ _] using hGWords)
  have vZero : v.indices 15040=0 := (ixH _ (by decide)).trans
    ((probe_index_frame initial _ (by decide)).trans hZero)
  let out:=run probeCacheAssignments {v with pc:=0}
  have output : out.indices 15020=v.indices 0 ∧ out.indices 15021=v.indices 15 ∧
      out.indices 15022=v.indices 1 ∧ out.indices 15024=v.indices 18 ∧
      out.indices 15025=v.indices 19 ∧ out.indices 15014=v.indices 17 :=
    probe_cache_values {v with pc:=0} vZero
  obtain ⟨eo,ho,_⟩:=program_correct probeCacheAssignments {v with pc:=0} rfl
  have middle:=sequence_execute (NLAPolynomialFullGcdHalfRoundProgram.halfRoundProgram power)
    (program probeCacheAssignments) th probeCacheAssignments.length {ready with pc:=0} v out eh hh eo ho
  obtain ⟨er,hr,_⟩:=program_correct probeAssignments initial hpc
  have all:=sequence_execute (program probeAssignments)
    (sequence (NLAPolynomialFullGcdHalfRoundProgram.halfRoundProgram power) (program probeCacheAssignments))
    probeAssignments.length (th+1+probeCacheAssignments.length) initial ready _ er hr middle.1 middle.2
  dsimp only
  refine ⟨probeAssignments.length+1+(th+1+probeCacheAssignments.length),_,all.1,all.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp only [relocateState]
  · exact output.1.trans nH
  · exact (output.1.trans_le bnH)
  · exact output.2.1.trans cH
  · exact output.2.2.1.trans mH
  · exact output.2.2.1.trans_le bmH
  · exact output.2.2.2.2.2.trans endH
  · exact tPos.trans_le (by rw [output.2.2.2.2.1])
  · exact output.2.2.2.2.1.trans_le tLE
  · simpa only [output.2.2.2.1,output.2.2.2.2.1] using tBefore
  · intro i hi
    change readComplex v.memory (out.indices 15021) i=_
    rw [output.2.1]
    exact cWords i (by simpa only [nH] using hi)
  · change TransformWords v.memory (out.indices 15024) (out.indices 15025) _
    simpa only [output.2.2.2.1,output.2.2.2.2.1] using tWords
  · simpa only [output.2.2.2.2.1] using tSupport
  · exact (congrArg (fun regs=>Complex.mk (regs 48) (regs 49)) (run_reals probeCacheAssignments {v with pc:=0})).trans halfWeight
  · apply Complex.ext
    · exact (congrFun (run_reals probeCacheAssignments {v with pc:=0}) 64).trans
        ((regH 64 (by decide)).trans (congrFun (run_reals probeAssignments initial) 64))
    · exact (congrFun (run_reals probeCacheAssignments {v with pc:=0}) 65).trans
        ((regH 65 (by decide)).trans (congrFun (run_reals probeAssignments initial) 65))
  · intro x hx
    exact (congrFun (run_memory probeCacheAssignments {v with pc:=0}) x).trans
      ((memH x (by simpa only [output.2.2.2.2.2] using hx)).trans
        (congrFun (run_memory probeAssignments initial) x))
  · intro i hi h14 h20 h21 h22 h24 h25
    have cache : out.indices i=v.indices i := by
      apply run_index_outside
      simp [probeCacheAssignments,destination,h14,h20,h21,h22,h24,h25]
    exact cache.trans ((ixH i (by omega)).trans (probe_index_frame initial i hi))
  · intro i hi
    exact (congrFun (run_reals probeCacheAssignments {v with pc:=0}) i).trans
      ((regH i hi).trans (congrFun (run_reals probeAssignments initial) i))
  · norm_num only [probeAssignments,probeCacheAssignments,List.length_cons,List.length_nil,
      Nat.cast_add,Nat.cast_ofNat] at costH ⊢
    linarith

end NLAPolynomialFullGcdOuterProbe
end
