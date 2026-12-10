module

public import SpectralRegularisation.Implementation.PolynomialFullGcdFrontierStagesWork
public import SpectralRegularisation.Implementation.PolynomialGcdFrontArithmeticWork
public import SpectralRegularisation.Implementation.BalancedRecoveryClockGeometryWork

@[expose] public section

/-! All outer iterations execute the SAME fixed instruction list. The
well-founded degree argument proves its actual trace; no recursion oracle,
iteration count, child trace, output or stopping certificate is an input. -/
noncomputable section
namespace NLAPolynomialFullGcdFrontierGenericRound
open DeterministicSpectralRegularisation Polynomial
open NLAPolynomialHalfGcdAlgebra NLAPolynomialFullGcdStep
open NLAPolynomialFullGcdOuterInvariant NLAPolynomialFullGcdOuterProbeInvariant
open NLAPolynomialFullGcdOuterControl NLAPolynomialFullGcdOuterData NLAPolynomialFullGcdOuterStages

attribute [local irreducible] rootProgram address blockLengths execute DeterministicSpectralRegularisation.step
  NLAPolynomialFullGcdOuterProbe.probeProgram NLAPolynomialFullGcdOuterBase.baseProgram
  NLAPolynomialFullGcdOuterPositive.positiveProgram


open NLAPolynomialFullGcdFrontierStages

def roundSpace (size : ℕ) : ℕ := 400000*(size+1)^2

theorem probe_bound (size cut : ℕ) (originalF originalG f g : Polynomial ℂ)
    (initial final : MachineState) (ticks : ℕ) (hpc : initial.pc=0)
    (h : LoopInvariant originalF originalG size cut f g initial)
    (hRun : execute (NLAPolynomialFullGcdOuterProbe.probeProgram 2) ticks initial=some final)
    (hHalt : Halted (NLAPolynomialFullGcdOuterProbe.probeProgram 2) final) :
    final.indices 15014≤ initial.indices 15014+200000*(size+1)^2 := by
  have hP: f.natDegree+1≤size := (current_effective_count h).trans h.count_f
  rw [probe_frontier size cut originalF originalG f g initial final ticks hpc h hRun hHalt]
  have hb:=NLAPolynomialGcdFrontArithmetic.whole_probe_base_front_bound
    (initial.indices 15014) size (initial.indices 15010) (initial.indices 15011)
    (f.natDegree+1) h.count_f h.count_g hP
  unfold halfEnd
  omega

theorem base_bound (size cut : ℕ) (originalF originalG f g : Polynomial ℂ)
    (initial final : MachineState) (ticks : ℕ) (hpc : initial.pc=0)
    (h : LoopInvariant originalF originalG size cut f g initial)
    (probe : ProbeOutput f g initial) (hStop : (halfPair f g).2=0)
    (hRun : execute (NLAPolynomialFullGcdOuterBase.baseProgram 4) ticks initial=some final)
    (hHalt : Halted (NLAPolynomialFullGcdOuterBase.baseProgram 4) final) :
    final.indices 15014≤ initial.indices 15014+200000*(size+1)^2 := by
  rw [base_frontier size cut originalF originalG f g initial final ticks hpc h probe hStop hRun hHalt]
  simpa using NLAPolynomialGcdFrontArithmetic.whole_probe_base_front_bound
    (initial.indices 15014) size 0 0 0 (by omega) (by omega) (by omega)

theorem positive_bound (size cut : ℕ) (originalF originalG f g : Polynomial ℂ)
    (initial final : MachineState) (ticks : ℕ) (hpc : initial.pc=0)
    (h : LoopInvariant originalF originalG size cut f g initial) (hD : (halfPair f g).2≠0)
    (hRun : execute (NLAPolynomialFullGcdOuterPositive.positiveProgram 2) ticks initial=some final)
    (hHalt : Halted (NLAPolynomialFullGcdOuterPositive.positiveProgram 2) final) :
    final.indices 15014≤ initial.indices 15014+200000*(size+1)^2 := by
  classical
  let P:=f.natDegree+1
  let C:=(halfPair f g).1
  let D:=(halfPair f g).2
  let CN:=C.natDegree+1
  let DN:=D.natDegree+1
  let Q:=NLATruncatedReciprocalMachine.workCapacity DN (CN-D.natDegree)
  have hP:P≤size := (current_effective_count h).trans h.count_f
  have hCounts:=NLAPolynomialFullGcdHalfProgress.half_count_progress f g h.degree_order CN DN rfl
    (by rw [if_neg hD])
  have hCN:CN≤size:=hCounts.1.trans hP
  have hDN:DN≤size:=(hCounts.2.trans (Nat.div_le_self P 2)).trans hP
  have hMax:max DN (CN-D.natDegree)≤size:=max_le hDN ((Nat.sub_le _ _).trans hCN)
  have hCap:=NLABalancedRecoveryClockGeometry.ceil_capacity_bound (max DN (CN-D.natDegree))
  have hMax':max 1 (max DN (CN-D.natDegree))≤size:=max_le (by have:=size_positive h;omega) hMax
  have hMul:=Nat.mul_le_mul_left 2 hMax'
  have hQ:Q≤4*size:=by dsimp only [Q,NLATruncatedReciprocalMachine.workCapacity];omega
  have hb:=NLAPolynomialGcdFrontArithmetic.whole_positive_front_bound
    (initial.indices 15014) size (initial.indices 15010) (initial.indices 15011) P CN DN Q
    h.count_f h.count_g hP hCN hDN hQ
  rw [positive_frontier size cut originalF originalG f g initial final ticks hpc h hD hRun hHalt]
  simpa only [continuationEnd,halfEnd,P,C,D,CN,DN,Q,Nat.add_assoc] using hb

theorem round_execution (power size cut : ℕ) (hPower : 0<power) (hFixed : power=2)
    (originalF originalG f g : Polynomial ℂ) (initial : MachineState)
    (hpc : initial.pc=address power 1)
    (h : LoopInvariant originalF originalG size cut f g initial)
    (nextRun : (hd : (halfPair f g).2≠0) → ∀ (next : MachineState),
      next.pc=address power 1 →
      LoopInvariant originalF originalG size (halfPair f g).2.natDegree
        (halfPair f g).2 ((halfPair f g).1%(halfPair f g).2) next →
      ∃ ticks final,execute (rootProgram power) ticks next=some final ∧ final.pc=address power 6 ∧
        Finished originalF originalG size final ∧ Window next final ∧ HighFrame next final ∧
        final.indices 15014≤next.indices 15014+((halfPair f g).2.natDegree+1)*roundSpace size) :
    ∃ ticks final,execute (rootProgram power) ticks initial=some final ∧ final.pc=address power 6 ∧
      Finished originalF originalG size final ∧ Window initial final ∧ HighFrame initial final ∧
      final.indices 15014≤ initial.indices 15014+(f.natDegree+1)*roundSpace size := by
  obtain ⟨tp,probeOut,ep,hp,invP,probeP,windowP,frameP⟩:=
    probe_boundary power size cut hPower originalF originalG f g initial h
  have hProbeBound:=probe_bound size cut originalF originalG f g {initial with pc:=0} probeOut tp rfl
    (NLAPolynomialFullGcdOuterPc.invariant_with_pc h 0) (by simpa only [hFixed] using ep) (by simpa only [hFixed] using hp)
  let afterProbe:=callResult power 1 2 probeOut
  have probeExec : execute (rootProgram power) (tp+1) initial=some afterProbe :=
    execute_call power 1 2 (NLAPolynomialFullGcdOuterProbe.probeProgram power) (by decide) rfl initial probeOut hpc tp ep hp
  have invAfter:=callResult_invariant power 1 2 size cut originalF originalG f g probeOut invP
  have probeAfter:=callResult_probe power 1 2 f g probeOut probeP
  have branchTrace:=branch_execute power afterProbe rfl invAfter.zero
  by_cases hd : (halfPair f g).2=0
  · let chosen:={afterProbe with pc:=address power 4}
    have flagZero : afterProbe.indices 15022=0 := by simpa only [hd,ite_true] using probeAfter.flag
    have chosenExec : execute (rootProgram power) 1 afterProbe=some chosen := by
      simpa only [flagZero,Nat.lt_irrefl,ite_false] using branchTrace
    have invChosen : LoopInvariant originalF originalG size cut f g chosen :=
      NLAPolynomialFullGcdOuterPc.invariant_with_pc invAfter _
    have probeChosen : ProbeOutput f g chosen := by
      rcases probeAfter with ⟨a,b,c,d,e,f1,g1,h1,i,j⟩
      exact ⟨a,b,c,d,e,f1,g1,h1,i,j⟩
    have hk : 2 ≤ 2^power := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
    obtain ⟨tb,baseOut,eb,hb,finishedB,windowB,frameB⟩:=
      base_boundary (2^power) size cut hk originalF originalG f g chosen invChosen probeChosen hd
    let afterBase:=callResult power 4 5 baseOut
    have baseExec : execute (rootProgram power) (tb+1) chosen=some afterBase :=
      execute_call power 4 5 (NLAPolynomialFullGcdOuterBase.baseProgram (2^power)) (by decide) rfl chosen baseOut rfl tb eb hb
    have finishedAfter:=finishedB.callResult power 4 5
    have finalFlag : afterBase.indices 15022=0 := finishedAfter.flag
    have repeatTrace:=repeat_execute power afterBase rfl finishedAfter.zero
    let last:={afterBase with pc:=address power 6}
    have lastExec : execute (rootProgram power) 1 afterBase=some last := by
      simpa only [finalFlag,Nat.lt_irrefl,ite_false] using repeatTrace
    have a:=NLAScalarTrialSelector.execute_trans _ (tp+1) 1 initial afterProbe chosen probeExec chosenExec
    have b:=NLAScalarTrialSelector.execute_trans _ (tp+1+1) (tb+1) initial chosen afterBase a baseExec
    have c:=NLAScalarTrialSelector.execute_trans _ (tp+1+1+(tb+1)) 1 initial afterBase last b lastExec
    have firstWindow : Window initial chosen:=⟨windowP.grows,windowP.memory⟩
    have lastWindow : Window chosen last:=⟨windowB.grows,windowB.memory⟩
    have firstFrame : HighFrame initial chosen:=⟨frameP.indices,frameP.registers⟩
    have lastFrame : HighFrame chosen last:=⟨frameB.indices,frameB.registers⟩
    have hProbeChosen0 : ProbeOutput f g {chosen with pc:=0} := by
      rcases probeChosen with ⟨a,b,c,d,e,f1,g1,h1,i,j⟩
      exact ⟨a,b,c,d,e,f1,g1,h1,i,j⟩
    have hBaseBound:=base_bound size cut originalF originalG f g {chosen with pc:=0} baseOut tb rfl
      (NLAPolynomialFullGcdOuterPc.invariant_with_pc invChosen 0) hProbeChosen0 hd
      (by simpa only [hFixed,show (2:ℕ)^2=4 from by decide] using eb)
      (by simpa only [hFixed,show (2:ℕ)^2=4 from by decide] using hb)
    have hRound : last.indices 15014≤ initial.indices 15014+roundSpace size := by
      change probeOut.indices 15014≤ initial.indices 15014+200000*(size+1)^2 at hProbeBound
      change baseOut.indices 15014≤probeOut.indices 15014+200000*(size+1)^2 at hBaseBound
      change baseOut.indices 15014≤ initial.indices 15014+roundSpace size
      unfold roundSpace;omega
    have hMul:roundSpace size≤(f.natDegree+1)*roundSpace size:=by
      simpa using Nat.mul_le_mul_right (roundSpace size) (show 1≤f.natDegree+1 by omega)
    exact ⟨tp+1+1+(tb+1)+1,last,c,rfl,finishedAfter.with_pc _,firstWindow.trans lastWindow,
      firstFrame.trans lastFrame,hRound.trans (Nat.add_le_add_left hMul _)⟩
  · let chosen:={afterProbe with pc:=address power 3}
    have flagPositive : 0 < afterProbe.indices 15022 := by rw [probeAfter.flag,if_neg hd];omega
    have chosenExec : execute (rootProgram power) 1 afterProbe=some chosen := by
      simpa only [if_pos flagPositive] using branchTrace
    have invChosen : LoopInvariant originalF originalG size cut f g chosen :=
      NLAPolynomialFullGcdOuterPc.invariant_with_pc invAfter _
    obtain ⟨tn,positiveOut,en,hn,invN,flagN,windowN,frameN⟩:=
      positive_boundary power size cut hPower originalF originalG f g chosen invChosen hd
    let afterPositive:=callResult power 3 5 positiveOut
    have positiveExec : execute (rootProgram power) (tn+1) chosen=some afterPositive :=
      execute_call power 3 5 (NLAPolynomialFullGcdOuterPositive.positiveProgram power) (by decide) rfl chosen positiveOut rfl tn en hn
    have invAfterPositive:=callResult_invariant power 3 5 size (halfPair f g).2.natDegree
      originalF originalG (halfPair f g).2 ((halfPair f g).1%(halfPair f g).2) positiveOut invN
    have flagAfterPositive : 0 < afterPositive.indices 15022 := by
      change 0 < positiveOut.indices 15022
      rw [flagN]
      exact flagPositive
    have repeatTrace:=repeat_execute power afterPositive rfl invAfterPositive.zero
    let next:={afterPositive with pc:=address power 1}
    have nextExec : execute (rootProgram power) 1 afterPositive=some next := by
      simpa only [if_pos flagAfterPositive] using repeatTrace
    have invNext : LoopInvariant originalF originalG size (halfPair f g).2.natDegree
        (halfPair f g).2 ((halfPair f g).1%(halfPair f g).2) next :=
      NLAPolynomialFullGcdOuterPc.invariant_with_pc invAfterPositive _
    obtain ⟨ti,last,ei,pcLast,finishedLast,windowLast,frameLast,hBoundLast⟩:=
      nextRun hd next rfl invNext
    have a:=NLAScalarTrialSelector.execute_trans _ (tp+1) 1 initial afterProbe chosen probeExec chosenExec
    have b:=NLAScalarTrialSelector.execute_trans _ (tp+1+1) (tn+1) initial chosen afterPositive a positiveExec
    have c:=NLAScalarTrialSelector.execute_trans _ (tp+1+1+(tn+1)) 1 initial afterPositive next b nextExec
    have d:=NLAScalarTrialSelector.execute_trans _ (tp+1+1+(tn+1)+1) ti initial next last c ei
    have firstWindow : Window initial chosen:=⟨windowP.grows,windowP.memory⟩
    have nextWindow : Window chosen next:=⟨windowN.grows,windowN.memory⟩
    have firstFrame : HighFrame initial chosen:=⟨frameP.indices,frameP.registers⟩
    have nextFrame : HighFrame chosen next:=⟨frameN.indices,frameN.registers⟩
    have hPositiveBound:=positive_bound size cut originalF originalG f g {chosen with pc:=0} positiveOut tn rfl
      (NLAPolynomialFullGcdOuterPc.invariant_with_pc invChosen 0) hd (by simpa only [hFixed] using en) (by simpa only [hFixed] using hn)
    have hRound : next.indices 15014≤ initial.indices 15014+roundSpace size := by
      change probeOut.indices 15014≤ initial.indices 15014+200000*(size+1)^2 at hProbeBound
      change positiveOut.indices 15014≤probeOut.indices 15014+200000*(size+1)^2 at hPositiveBound
      change positiveOut.indices 15014≤ initial.indices 15014+roundSpace size
      unfold roundSpace;omega
    have hProgress:(halfPair f g).2.natDegree+1+1≤f.natDegree+1:=by
      have hlt:=continued_size_lt f g hd
      change (halfPair f g).2.natDegree<f.natDegree at hlt
      omega
    have hEnd : last.indices 15014≤ initial.indices 15014+(f.natDegree+1)*roundSpace size:=by
      calc
        _≤next.indices 15014+((halfPair f g).2.natDegree+1)*roundSpace size:=hBoundLast
        _≤(initial.indices 15014+roundSpace size)+((halfPair f g).2.natDegree+1)*roundSpace size:=
          Nat.add_le_add_right hRound _
        _=initial.indices 15014+((halfPair f g).2.natDegree+1+1)*roundSpace size:=by ring
        _≤_:=Nat.add_le_add_left (Nat.mul_le_mul_right (roundSpace size) hProgress) _
    exact ⟨tp+1+1+(tn+1)+1+ti,last,d,pcLast,finishedLast,
      (firstWindow.trans nextWindow).trans windowLast,(firstFrame.trans nextFrame).trans frameLast,hEnd⟩

end NLAPolynomialFullGcdFrontierGenericRound
end
