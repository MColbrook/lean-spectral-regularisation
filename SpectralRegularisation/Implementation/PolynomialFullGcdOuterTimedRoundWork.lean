module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterTimedStagesWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdRoundCountWork

@[expose] public section

/-! All outer iterations execute the SAME fixed instruction list. The
well-founded degree argument proves its actual trace; no recursion oracle,
iteration count, child trace, output or stopping certificate is an input. -/
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialFullGcdOuterTimedRound
open DeterministicSpectralRegularisation Polynomial
open NLAPolynomialHalfGcdAlgebra NLAPolynomialFullGcdStep
open NLAPolynomialFullGcdOuterInvariant NLAPolynomialFullGcdOuterProbeInvariant
open NLAPolynomialFullGcdOuterControl NLAPolynomialFullGcdOuterData NLAPolynomialFullGcdOuterTimedStages

open NLAPolynomialFullGcdOuterClockBudget NLAPolynomialFullGcdRoundCount

attribute [local irreducible] rootProgram address blockLengths execute DeterministicSpectralRegularisation.step
  NLAPolynomialFullGcdOuterProbe.probeProgram NLAPolynomialFullGcdOuterBase.baseProgram
  NLAPolynomialFullGcdOuterPositive.positiveProgram

theorem round_execution (power size cut : ℕ) (hPower : 0 < power)
    (originalF originalG f g : Polynomial ℂ) (initial : MachineState)
    (hpc : initial.pc=address power 1)
    (h : LoopInvariant originalF originalG size cut f g initial)
    (nextRun : (hd : (halfPair f g).2≠0) → ∀ (next : MachineState),
      next.pc=address power 1 →
      (nextInvariant : LoopInvariant originalF originalG size (halfPair f g).2.natDegree
        (halfPair f g).2 ((halfPair f g).1%(halfPair f g).2) next) →
      ∃ ticks final,execute (rootProgram power) ticks next=some final ∧ final.pc=address power 6 ∧
        Finished originalF originalG size final ∧ Window next final ∧ HighFrame next final ∧
        (ticks:ℝ) ≤ (outerRounds (halfPair f g).2 ((halfPair f g).1%(halfPair f g).2)
          nextInvariant.nonzero nextInvariant.degree_order:ℝ)*roundBudget power size) :
    ∃ ticks final,execute (rootProgram power) ticks initial=some final ∧ final.pc=address power 6 ∧
      Finished originalF originalG size final ∧ Window initial final ∧ HighFrame initial final ∧
      (ticks:ℝ) ≤ (outerRounds f g h.nonzero h.degree_order:ℝ)*roundBudget power size := by
  obtain ⟨tp,probeOut,ep,hp,invP,probeP,windowP,frameP,costP⟩:=
    probe_boundary power size cut hPower originalF originalG f g initial h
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
    obtain ⟨tb,baseOut,eb,hb,finishedB,windowB,frameB,costB⟩:=
      base_boundary power (2^power) size cut hPower hk rfl originalF originalG f g chosen invChosen probeChosen hd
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
    have rounds : outerRounds f g h.nonzero h.degree_order=1 := by
      rw [outerRounds.eq_1,dif_pos hd]
    have time : ((tp+1+1+(tb+1)+1:ℕ):ℝ) ≤
        (outerRounds f g h.nonzero h.degree_order:ℝ)*roundBudget power size := by
      rw [rounds,Nat.cast_one,one_mul]
      simp only [Nat.cast_add,Nat.cast_one]
      unfold roundBudget
      have hHalf:=halfBudget_nonnegative power size
      have hNonbase:=nonbaseBudget_nonnegative power size
      linarith only [costP,costB,hHalf,hNonbase]
    exact ⟨tp+1+1+(tb+1)+1,last,c,rfl,finishedAfter.with_pc _,firstWindow.trans lastWindow,
      firstFrame.trans lastFrame,time⟩
  · let chosen:={afterProbe with pc:=address power 3}
    have flagPositive : 0 < afterProbe.indices 15022 := by rw [probeAfter.flag,if_neg hd];omega
    have chosenExec : execute (rootProgram power) 1 afterProbe=some chosen := by
      simpa only [if_pos flagPositive] using branchTrace
    have invChosen : LoopInvariant originalF originalG size cut f g chosen :=
      NLAPolynomialFullGcdOuterPc.invariant_with_pc invAfter _
    obtain ⟨tn,positiveOut,en,hn,invN,flagN,windowN,frameN,costN⟩:=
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
    obtain ⟨ti,last,ei,pcLast,finishedLast,windowLast,frameLast,costI⟩:=
      nextRun hd next rfl invNext
    have a:=NLAScalarTrialSelector.execute_trans _ (tp+1) 1 initial afterProbe chosen probeExec chosenExec
    have b:=NLAScalarTrialSelector.execute_trans _ (tp+1+1) (tn+1) initial chosen afterPositive a positiveExec
    have c:=NLAScalarTrialSelector.execute_trans _ (tp+1+1+(tn+1)) 1 initial afterPositive next b nextExec
    have d:=NLAScalarTrialSelector.execute_trans _ (tp+1+1+(tn+1)+1) ti initial next last c ei
    have firstWindow : Window initial chosen:=⟨windowP.grows,windowP.memory⟩
    have nextWindow : Window chosen next:=⟨windowN.grows,windowN.memory⟩
    have firstFrame : HighFrame initial chosen:=⟨frameP.indices,frameP.registers⟩
    have nextFrame : HighFrame chosen next:=⟨frameN.indices,frameN.registers⟩
    have rounds : outerRounds f g h.nonzero h.degree_order=
        outerRounds (halfPair f g).2 ((halfPair f g).1%(halfPair f g).2) invNext.nonzero invNext.degree_order+1 := by
      rw [outerRounds.eq_1,dif_neg hd]
      all_goals simp only [continuedPair]
    have time : ((tp+1+1+(tn+1)+1+ti:ℕ):ℝ) ≤
        (outerRounds f g h.nonzero h.degree_order:ℝ)*roundBudget power size := by
      rw [rounds]
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      unfold roundBudget at *
      linarith only [costP,costN,costI]
    exact ⟨tp+1+1+(tn+1)+1+ti,last,d,pcLast,finishedLast,
      (firstWindow.trans nextWindow).trans windowLast,(firstFrame.trans nextFrame).trans frameLast,time⟩

end NLAPolynomialFullGcdOuterTimedRound
end
