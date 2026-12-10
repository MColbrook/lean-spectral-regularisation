module

public import SpectralRegularisation.Implementation.PolynomialFullGcdRawContinuationProgramWork

@[expose] public section

/-! Raw coefficient-input nonbase outer round. The half-transform, pair,
quotient, leading coefficients, scalar factor and continued transform are all
computed. A surrounding conditional outer loop supplies the nonzero-D branch. -/
noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialFullGcdRawContinuationExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAPolynomialHalfGcdAlgebra NLAPolynomialFullGcdStep NLAPolynomialFullGcdNonbaseBounds
open NLAPolynomialFullGcdRawContinuationProgram
open NLAPolynomialHalfGcdRawFrontAllocation
open NLAPolynomialFullGcdHalfRoundRate NLAPolynomialHalfGcdProductGrowth
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)
attribute [local irreducible] run

theorem continuedProgram_correct (power N M sourceF sourceG arena : ℕ) (hPower : 0 < power)
    (f g : Polynomial ℂ) (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) (hD : (halfPair f g).2 ≠ 0)
    (initial : MachineState) (hpc : initial.pc=0)
    (hN : initial.indices 2000=N) (hM : initial.indices 2001=M)
    (hF : initial.indices 2002=sourceF) (hG : initial.indices 2003=sourceG)
    (hA : initial.indices 2004=arena)
    (hFBefore : sourceF+2*N ≤ arena) (hGBefore : sourceG+2*M ≤ arena)
    (hFWords : ∀ i < N,readComplex initial.memory sourceF i=f.coeff i)
    (hGWords : ∀ i < M,readComplex initial.memory sourceG i=g.coeff i) :
    let P:=f.natDegree+1
    let E:=arena+allocatedBound (2^power) N M f+39*P
    let stride:=(4+67*(2^power))*P
    let C:=(halfPair f g).1
    let D:=(halfPair f g).2
    let B:=E+12*P+4*stride
    let CN:=C.natDegree+1
    let DN:=D.natDegree+1
    let Q:=NLATruncatedReciprocalMachine.workCapacity DN (CN-D.natDegree)
    let F:=B+4*DN+2*CN+(10+67*(2^power))*Q
    let target:=F+2+14*(N+M+Q)+8*((4+67*(2^power))*(N+M+Q))
    let finish:=target+8*(N+M)
    ∃ ticks final,execute (continuedProgram power) ticks initial=some final ∧
      Halted (continuedProgram power) final ∧
      final.indices 0=DN ∧ final.indices 1=CN ∧
      final.indices 0 ≤ P/2 ∧ final.indices 1 ≤ P ∧
      final.indices 15=E+12*P+2*stride ∧ final.indices 16=B+4*DN ∧
      final.indices 17=finish ∧ final.indices 18=target ∧ final.indices 19=N+M ∧
      (∀ i < DN,readComplex final.memory (final.indices 15) i=D.coeff i) ∧
      (∀ i < CN,readComplex final.memory (final.indices 16) i=(C%D).coeff i) ∧
      TransformWords final.memory target (N+M) (continuedTransform f g) ∧
      (∀ r < 4,(NLAPolynomialMatrixJoin.entry (continuedTransform f g) r).degree < ((N+M : ℕ) : WithBot ℕ)) ∧
      word final 64 65=word initial 64 65*(NLAPolynomialResultantPrefix.prefixWeight (P/2) f g*
        ((-1)^(C.natDegree*D.natDegree)*D.leadingCoeff^C.natDegree/C.leadingCoeff^D.natDegree)) ∧
      (∀ x,x < arena ∨ finish ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,14020 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ halfRoundRateConstant power*((Nat.clog 2 (N+M+1):ℝ)+1)^2*((N+M:ℕ):ℝ)^exponent power+
        (NLAPolynomialFullGcdNonbaseProgram.nonbaseClock (2^power) (N+M) CN DN : ℝ)+3 := by
  let ready:=run capAssignments initial
  have frame (i : ℕ) (hi : i ≠ 14000) : ready.indices i=initial.indices i := by
    apply run_index_outside
    simp [capAssignments,destination,hi]
  have capReady : ready.indices 14000=N+M := by
    simp [ready,capAssignments,run,applyAssignment,value,destination,hN,hM]
  obtain ⟨th,v,eh,hh,nH,mH,bnH,bmH,cH,dH,endH,cWords,dWords,tPos,tLE,tBefore,tWords,
    tSupport,halfWeight,detHalf,memH,ixH,regH,costH⟩:=
    NLAPolynomialFullGcdHalfRoundFast.halfRoundProgram_fast_correct power N M sourceF sourceG arena
      hPower f g hf hg hNonzero hOrder {ready with pc:=0} rfl
      ((frame _ (by decide)).trans hN) ((frame _ (by decide)).trans hM)
      ((frame _ (by decide)).trans hF) ((frame _ (by decide)).trans hG)
      ((frame _ (by decide)).trans hA) hFBefore hGBefore
      (by simpa only [show ready.memory=initial.memory from run_memory _ _] using hFWords)
      (by simpa only [show ready.memory=initial.memory from run_memory _ _] using hGWords)
  let P:=f.natDegree+1
  let k:=2^power
  let E:=arena+allocatedBound k N M f+39*P
  let stride:=(4+67*k)*P
  let C:=(halfPair f g).1
  let D:=(halfPair f g).2
  let B:=E+12*P+4*stride
  let CN:=C.natDegree+1
  let DN:=D.natDegree+1
  have pN : P ≤ N := by
    rw [degree_eq_natDegree hNonzero] at hf
    exact_mod_cast hf
  have hk : 2 ≤ k := by
    obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hPower)
    dsimp only [k]
    rw [pow_succ]
    have positive : 0 < 2^r := by positivity
    omega
  have nonzeroC : C ≠ 0:=half_first_nonzero f g hNonzero
  have mCount : v.indices 1=DN := by simpa only [ite_eq_right hD] using mH
  have countC : v.indices 0=CN:=nH
  have cnP : CN ≤ P := by simpa only [countC] using bnH
  have dnP : DN ≤ P := by rw [←mCount];omega
  have spans:=half_array_spans k P E CN DN cnP dnP
  have cW : ∀ i < CN,readComplex v.memory (E+12*P) i=C.coeff i := by
    intro i hi
    simpa only [cH] using cWords i (by simpa only [nH] using hi)
  have dW : ∀ i < DN,readComplex v.memory (E+12*P+2*stride) i=D.coeff i := by
    intro i hi
    simpa only [dH] using dWords i (by simpa only [mCount] using hi)
  have tDegrees : (halfTransform f g).a.degree < (v.indices 19 : WithBot ℕ) ∧
      (halfTransform f g).b.degree < (v.indices 19 : WithBot ℕ) ∧
      (halfTransform f g).c.degree < (v.indices 19 : WithBot ℕ) ∧
      (halfTransform f g).d.degree < (v.indices 19 : WithBot ℕ) :=
    ⟨tSupport 0 (by decide),tSupport 1 (by decide),tSupport 2 (by decide),tSupport 3 (by decide)⟩
  have tBound : v.indices 19 ≤ N+M:=tLE.trans (by omega)
  have beforeE : v.indices 18+8*v.indices 19 ≤ E:=tBefore
  have beforeT : v.indices 18+8*v.indices 19 ≤ B:=beforeE.trans (by dsimp only [B];omega)
  have vCap : v.indices 14000=N+M:=(ixH _ (by decide)).trans capReady
  obtain ⟨tn,out,en,hn,nO,mO,dO,rO,endO,matO,tO,dOutput,rOutput,tOutput,globalOutput,
    memO,ixO,regO,costO⟩:=
    NLAPolynomialFullGcdNonbaseExecution.nonbaseProgram_correct k (N+M) (E+12*P) (E+12*P+2*stride)
      (v.indices 18) (v.indices 19) B hk C D (halfTransform f g) nonzeroC hD
      (by omega) tBound tDegrees spans.1 spans.2 beforeT {v with pc:=0} rfl nH mCount cH dH endH
      rfl rfl vCap cW dW tWords
  have inner:=sequence_execute (NLAPolynomialFullGcdHalfRoundProgram.halfRoundProgram power)
    (NLAPolynomialFullGcdNonbaseProgram.nonbaseProgram k) th tn {ready with pc:=0} v out eh hh en hn
  obtain ⟨ec,hc,_⟩:=program_correct capAssignments initial hpc
  have all:=sequence_execute (program capAssignments)
    (sequence (NLAPolynomialFullGcdHalfRoundProgram.halfRoundProgram power)
      (NLAPolynomialFullGcdNonbaseProgram.nonbaseProgram k))
    1 (th+1+tn) initial ready
    (relocateState (NLAPolynomialFullGcdHalfRoundProgram.halfRoundProgram power).length out)
    ec hc inner.1 inner.2
  have initialGlobal : word v 64 65=word initial 64 65 := by
    apply Complex.ext
    · exact (regH 64 (by decide)).trans (congrFun (run_reals capAssignments initial) 64)
    · exact (regH 65 (by decide)).trans (congrFun (run_reals capAssignments initial) 65)
  refine ⟨1+1+(th+1+tn),_,all.1,all.2,nO,mO,?_,?_,dO,rO,endO,matO,tO,?_,?_,tOutput,?_,?_,?_,?_,?_,?_⟩
  · change out.indices 0 ≤ P/2
    calc out.indices 0=DN := nO
      _ = v.indices 1 := mCount.symm
      _ ≤ P/2 := bmH
  · change out.indices 1 ≤ P
    calc out.indices 1=CN := mO
      _ = v.indices 0 := countC.symm
      _ ≤ P := bnH
  · intro i hi
    change readComplex out.memory (out.indices 15) i=D.coeff i
    rw [dO]
    exact dOutput i hi
  · intro i hi
    change readComplex out.memory (out.indices 16) i=(C%D).coeff i
    rw [rO]
    exact rOutput i hi
  · exact continued_support_at_capacity f g hOrder hD (N+M) (by omega)
  · change word out 64 65= _
    change word out 64 65=word v 64 65*(word v 48 49*
      ((-1)^(C.natDegree*D.natDegree)*D.leadingCoeff^C.natDegree/C.leadingCoeff^D.natDegree)) at globalOutput
    simpa only [initialGlobal,halfWeight] using globalOutput
  · intro x hx
    change out.memory x=initial.memory x
    have arenaLeB : arena ≤ B:=by dsimp only [B,E];omega
    have bFinish : B ≤ out.indices 17:=by rw [endO];omega
    have hxO : x < B ∨ out.indices 17 ≤ x := by
      rcases hx with hx|hx
      · left;exact lt_of_lt_of_le hx arenaLeB
      · right;rw [endO];exact hx
    have hxH : x < arena ∨ B ≤ x := by
      rcases hx with hx|hx
      · left;exact hx
      · right
        rw [endO] at bFinish
        exact bFinish.trans hx
    exact (memO x (by simpa only [endO] using hxO)).trans ((memH x (by simpa only [endH] using hxH)).trans (congrFun (run_memory capAssignments initial) x))
  · intro i hi
    exact (ixO i hi).trans ((ixH i (by omega)).trans (frame i (by omega)))
  · intro i hi
    exact (regO i hi).trans ((regH i (by omega)).trans (congrFun (run_reals capAssignments initial) i))
  · have naturalCost : (tn:ℝ) ≤ (NLAPolynomialFullGcdNonbaseProgram.nonbaseClock k (N+M) CN DN:ℝ) := by
      exact_mod_cast costO
    norm_num only [Nat.cast_add,Nat.cast_ofNat] at costH naturalCost ⊢
    linarith

end NLAPolynomialFullGcdRawContinuationExecution
end
