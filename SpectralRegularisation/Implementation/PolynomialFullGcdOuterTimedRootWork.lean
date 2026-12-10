module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterTimedLoopWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterReturnWork

@[expose] public section

/-! Whole ordinary-input execution of the fixed outer-GCD program. It returns
an unnormalized nonzero gcd and every coefficient of the actual full Euclidean
transform. Normalization, modular inverse and uniform time are separate clients. -/
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialFullGcdOuterTimedRoot
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra
open NLAPolynomialFullGcdOuterInvariant NLAPolynomialFullGcdOuterControl
open NLAPolynomialFullGcdOuterData NLAPolynomialFullGcdOuterTimedLoop
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)
open NLAPolynomialFullGcdRoundCount NLAPolynomialFullGcdOuterClockBudget
attribute [local irreducible] rootProgram address blockLengths execute DeterministicSpectralRegularisation.step

theorem rootProgram_correct (power N M sourceF sourceG arena : ℕ) (hPower : 0 < power)
    (f g : Polynomial ℂ) (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree)
    (initial : MachineState) (hpc : initial.pc=0)
    (hN : initial.indices 2000=N) (hM : initial.indices 2001=M)
    (hF : initial.indices 2002=sourceF) (hG : initial.indices 2003=sourceG)
    (hA : initial.indices 2004=arena)
    (hFBefore : sourceF+2*N ≤ arena) (hGBefore : sourceG+2*M ≤ arena)
    (hFWords : ∀ i < N,readComplex initial.memory sourceF i=f.coeff i)
    (hGWords : ∀ i < M,readComplex initial.memory sourceG i=g.coeff i) :
    let T:=partialTransform 0 f g
    let C:=(act T f g).1
    ∃ ticks final,execute (rootProgram power) ticks initial=some final ∧ Halted (rootProgram power) final ∧
      final.indices 0=C.natDegree+1 ∧ final.indices 1=0 ∧ final.indices 17=2*(N+M) ∧ C≠0 ∧
      (∀ i < C.natDegree+1,readComplex final.memory (final.indices 15) i=C.coeff i) ∧
      TransformWords final.memory (final.indices 16) (final.indices 17) T ∧
      (∀ r < 4,(NLAPolynomialMatrixJoin.entry T r).degree < (final.indices 17 : WithBot ℕ)) ∧
      final.indices 15+2*final.indices 0 ≤ final.indices 16 ∧
      final.indices 16+8*final.indices 17 ≤ final.indices 18 ∧ arena+8 ≤ final.indices 18 ∧
      word final 64 65=NLAPolynomialResultantPrefix.prefixWeight 0 f g ∧
      (∀ x, x < arena ∨ final.indices 18 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i, 15060 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i, 70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks:ℝ) ≤ (outerRounds f g hNonzero hOrder:ℝ)*roundBudget power (N+M)+53 := by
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
  obtain ⟨tl,beforeReturn,loopExec,pcReturn,finished,window,frames,loopTime⟩:=
    loop_execution power (N+M) (f.natDegree+1) hPower f g f g start rfl invariant
  obtain ⟨out,returnExec,returnHalt,cCount,zero,cBase,rBase,rCount,finish,memoryReturn,registerReturn,indexReturn⟩:=
    NLAPolynomialFullGcdOuterReturn.return_execution power beforeReturn pcReturn finished.zero
  have a:=NLAScalarTrialSelector.execute_trans _ (45+1) tl initial start beforeReturn first loopExec
  have b:=NLAScalarTrialSelector.execute_trans _ (45+1+tl) 7 initial beforeReturn out a returnExec
  dsimp only
  refine ⟨45+1+tl+7,out,b,returnHalt,cCount.trans finished.first_count,zero,
    rCount.trans finished.matrix_count,finished.first_nonzero,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [cBase,memoryReturn]
    exact finished.first_words i hi
  · rw [rBase,rCount,memoryReturn]
    exact finished.matrix_words
  · simpa only [rCount] using finished.matrix_support
  · rw [cBase,cCount,rBase]
    exact finished.first_before
  · rw [rBase,rCount,finish]
    exact finished.matrix_before
  · rw [finish]
    exact (show arena+8=start.indices 15014 from frontStart.symm).trans_le window.grows
  · change word out 64 65=_
    have same : word out 64 65=word beforeReturn 64 65:=congrArg (fun regs=>Complex.mk (regs 64) (regs 65)) registerReturn
    exact same.trans finished.weight
  · intro x hx
    rw [memoryReturn]
    have earlier : x < start.indices 15014 ∨ beforeReturn.indices 15014 ≤ x := by
      have a:=window.grows
      change x < arena ∨ out.indices 18 ≤ x at hx
      rw [finish] at hx
      change startOut.indices 15014 ≤ beforeReturn.indices 15014 at a
      rw [frontStart] at a
      change x < startOut.indices 15014 ∨ beforeReturn.indices 15014 ≤ x
      rw [frontStart]
      omega
    have old : x < initial.indices 2004 ∨ initial.indices 2004+8 ≤ x := by
      rw [hA]
      have a:=window.grows
      change startOut.indices 15014 ≤ beforeReturn.indices 15014 at a
      rw [frontStart] at a
      rw [finish] at hx
      omega
    exact (window.memory x earlier).trans (startMem x old)
  · intro i hi
    exact (indexReturn i (by omega)).trans ((frames.indices i hi).trans (startIx i hi))
  · intro i hi
    exact (congrFun registerReturn i).trans ((frames.registers i hi).trans (startReg i (by omega)))

  · simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    linarith only [loopTime]

end NLAPolynomialFullGcdOuterTimedRoot
end
