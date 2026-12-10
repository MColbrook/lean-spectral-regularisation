module

public import SpectralRegularisation.Implementation.PolynomialFullGcdFrontierGenericRoundWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdMonicRootWork

@[expose] public section

/-! The SAME power2 whole outer-GCD and monic-result programs have additive
polynomial allocation fronts. All stage executions and the finite degree
induction are derived from ordinary arrays. No bound/frontier/trace is a raw
input. Old semantic/sequencing arguments are attributed reuse, credit0. -/
noncomputable section
set_option autoImplicit false
namespace NLAPolynomialFullGcdFrontierExecution
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLAPolynomialHalfGcdAlgebra NLAPolynomialFullGcdStep
  NLAPolynomialFullGcdOuterInvariant NLAPolynomialFullGcdOuterControl NLAPolynomialFullGcdOuterData
  NLAPolynomialFullGcdFrontierGenericRound NLAPolynomialFullGcdPreparedMonicResult
  NLAComplexPolynomialScale
attribute [local irreducible] rootProgram address blockLengths execute DeterministicSpectralRegularisation.step

def outerFront (size arena : ℕ) : ℕ := arena+8+size*roundSpace size
def monicFront (size arena : ℕ) : ℕ := outerFront size arena+12*size

theorem loop_execution (power size cut : ℕ) (hPower : 0<power) (hFixed : power=2)
    (originalF originalG f g : Polynomial ℂ) (initial : MachineState)
    (hpc : initial.pc=address power 1)
    (h : LoopInvariant originalF originalG size cut f g initial) :
    ∃ ticks final,execute (rootProgram power) ticks initial=some final ∧ final.pc=address power 6 ∧
      Finished originalF originalG size final ∧ Window initial final ∧ HighFrame initial final ∧
      final.indices 15014 ≤ initial.indices 15014+(f.natDegree+1)*roundSpace size := by
  apply NLAPolynomialFullGcdFrontierGenericRound.round_execution power size cut hPower hFixed originalF originalG f g initial hpc h
  intro hd next nextPc nextInv
  exact loop_execution power size (halfPair f g).2.natDegree hPower hFixed originalF originalG
    (halfPair f g).2 ((halfPair f g).1%(halfPair f g).2) next nextPc nextInv
termination_by f.natDegree
decreasing_by exact continued_size_lt f g hd

theorem rootProgram_frontier (power N M sourceF sourceG arena : ℕ) (hPower : 0<power) (hFixed : power=2)
    (f g : Polynomial ℂ) (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f≠0) (hOrder : g.natDegree≤f.natDegree)
    (initial : MachineState) (hpc : initial.pc=0)
    (hN : initial.indices 2000=N) (hM : initial.indices 2001=M)
    (hF : initial.indices 2002=sourceF) (hG : initial.indices 2003=sourceG)
    (hA : initial.indices 2004=arena)
    (hFBefore : sourceF+2*N≤arena) (hGBefore : sourceG+2*M≤arena)
    (hFWords : ∀ i<N,readComplex initial.memory sourceF i=f.coeff i)
    (hGWords : ∀ i<M,readComplex initial.memory sourceG i=g.coeff i) :
    ∃ ticks final,execute (rootProgram power) ticks initial=some final ∧ Halted (rootProgram power) final ∧
      final.indices 18 ≤ outerFront (N+M) arena := by
  obtain ⟨startOut,startExec,startHalt,startIndex,identityWords,startWeight,startMem,startIx,startReg⟩:=
    NLAPolynomialFullGcdOuterInitial.initializeProgram_correct initial hpc
  obtain ⟨other,otherExec,otherHalt,invariantOther,otherMem,otherIx,otherReg⟩:=
    initialize_invariant N M sourceF sourceG arena f g hf hg hNonzero hOrder initial hpc
      hN hM hF hG hA hFBefore hGBefore hFWords hGWords
  have equal : other=startOut:=Option.some.inj (otherExec.symm.trans startExec)
  have invariantStart : LoopInvariant f g (N+M) (f.natDegree+1) f g startOut := by
    simpa only [equal] using invariantOther
  have frontStart : startOut.indices 15014=arena+8 := by
    rw [startIndex _ (by decide) (by decide) (by decide)]
    have values:=NLAPolynomialFullGcdOuterArguments.initial_values initial
    rw [values.2.2.2.2.2.2.2.2.2.2.2.2.1,hA]
  let start:=callResult power 0 1 startOut
  have normalized : {initial with pc:=0}=initial := by rw [←hpc]
  have pc0 : initial.pc=address power 0 := by
    simpa only [address,List.take_zero,List.sum_nil] using hpc
  have first : execute (rootProgram power) (45+1) initial=some start :=
    execute_call power 0 1 NLAPolynomialFullGcdOuterInitial.initializeProgram (by decide) rfl initial startOut pc0 45
      (by simpa only [normalized] using startExec) startHalt
  have invariant:=callResult_invariant power 0 1 (N+M) (f.natDegree+1) f g f g startOut invariantStart
  obtain ⟨tl,beforeReturn,loopExec,pcReturn,finished,window,frames,hLoopFront⟩:=
    loop_execution power (N+M) (f.natDegree+1) hPower hFixed f g f g start rfl invariant
  obtain ⟨out,returnExec,returnHalt,cCount,zero,cBase,rBase,rCount,finish,memoryReturn,registerReturn,indexReturn⟩:=
    NLAPolynomialFullGcdOuterReturn.return_execution power beforeReturn pcReturn finished.zero
  have a:=NLAScalarTrialSelector.execute_trans _ (45+1) tl initial start beforeReturn first loopExec
  have b:=NLAScalarTrialSelector.execute_trans _ (45+1+tl) 7 initial beforeReturn out a returnExec
  refine ⟨45+1+tl+7,out,b,returnHalt,?_⟩
  rw [finish]
  have hP : f.natDegree+1≤N := by
    rw [Polynomial.degree_eq_natDegree hNonzero] at hf
    exact WithBot.coe_lt_coe.mp hf
  have hSize : f.natDegree+1≤N+M:=by omega
  change beforeReturn.indices 15014≤startOut.indices 15014+(f.natDegree+1)*roundSpace (N+M) at hLoopFront
  rw [frontStart] at hLoopFront
  exact hLoopFront.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (roundSpace (N+M)) hSize) (arena+8))

theorem monicGcdProgram_frontier (power N M sourceF sourceG arena : ℕ) (hPower : 0<power) (hFixed : power=2)
    (f g : Polynomial ℂ) (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f≠0) (hOrder : g.natDegree≤f.natDegree)
    (initial : MachineState) (hpc : initial.pc=0)
    (hN : initial.indices 2000=N) (hM : initial.indices 2001=M)
    (hF : initial.indices 2002=sourceF) (hG : initial.indices 2003=sourceG)
    (hA : initial.indices 2004=arena)
    (hFBefore : sourceF+2*N≤arena) (hGBefore : sourceG+2*M≤arena)
    (hFWords : ∀ i<N,readComplex initial.memory sourceF i=f.coeff i)
    (hGWords : ∀ i<M,readComplex initial.memory sourceG i=g.coeff i) :
    ∃ ticks final,execute (NLAPolynomialFullGcdMonicRoot.monicGcdProgram power) ticks initial=some final ∧
      Halted (NLAPolynomialFullGcdMonicRoot.monicGcdProgram power) final ∧
      final.indices 18 ≤ monicFront (N+M) arena := by
  let T:=partialTransform 0 f g
  let Cpoly:=(act T f g).1
  obtain ⟨tr,u,er,sr,un,u1,ucap,hC,cWords,tWords,tDeg,cSep,tEnd,frontPos,weight,mem,ix,reg⟩:=
    NLAPolynomialFullGcdOuterRoot.rootProgram_correct power N M sourceF sourceG arena hPower f g hf hg hNonzero hOrder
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
  have whole:=NLAPolynomialFirstReturn.sequence_execute (NLAPolynomialFullGcdOuterControl.rootProgram power) preparedMonicResultProgram
    tr tn initial u v er sr en sn
  obtain ⟨tb,w,eb,hb,hEnd⟩:=rootProgram_frontier power N M sourceF sourceG arena hPower hFixed f g hf hg hNonzero hOrder
    initial hpc hN hM hF hG hA hFBefore hGBefore hFWords hGWords
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ er eb sr hb).2
  have hU : u.indices 18≤outerFront (N+M) arena:=by rw [same];exact hEnd
  refine ⟨tr+1+tn,relocateState (rootProgram power).length v,whole.1,whole.2,?_⟩
  change v.indices 18≤monicFront (N+M) arena
  rw [vf,ucap]
  unfold monicFront
  omega

end NLAPolynomialFullGcdFrontierExecution
end
