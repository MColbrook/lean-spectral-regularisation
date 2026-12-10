module

/- Attributed source port of BatchedCoreStoppedLoopWork; original pinned source SHA256 67d532788fcf9f14ead44ac99d3f2e017cf03226ddbb68596e4e23a3308ded2d. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedIterationWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedFinishWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedScheduleWork

@[expose] public section

/-! The clock below is ghost accounting for the actual finite loop. Neither
the dyadic depth nor this recursively defined budget is read by the program. -/
noncomputable section
namespace NLAFFTClientBatchedCoreStoppedLoop
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedProgram NLAFFTClientBatchedCoreStoppedCode
open NLAFFTClientBatchedCoreStoppedData NLAFFTClientBatchedCoreStoppedCache NLAFFTClientBatchedCoreStoppedRootStorage
open NLAFFTClientBatchedCoreStoppedSlotRead NLAFFTClientBatchedCoreStoppedSlotInputs NLAFFTClientBatchedCoreStoppedSchedule
open NLAFFTClientBatchedCoreLeafRepackAlgebra
variable {q R : ℕ}

def tailClock (K q R : ℕ) (L : Layout) : (depth level g shift vs ws : ℕ) → ℕ
  | 0,_,g,shift,vs,ws =>
      NLAFFTClientBatchedCorePackedLeafData.closedClock K q R (currentLayout L g 1 shift vs ws)+19
  | d+1,level,g,shift,vs,ws =>
      if 2*g<L.alpha then
        NLAFFTClientBatchedCoreSharedLowerExecution.sharedClock K q R (lowerLayout L g (2^d) shift vs ws)+
          NLAFFTClientBatchedCoreStoppedCrossCall.crossClock L g (2^d)+3*2^d+28+
          tailClock K q R L d (level+1) (2*g) (shift+2^d)
            (slotLeft L (level+1)) (slotRight L (level+1))
      else NLAFFTClientBatchedCorePackedLeafData.closedClock K q R
        (currentLayout L g (2^(d+1)) shift vs ws)+19

theorem tail_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (v : RootStorage L) (depth : ℕ) :
    ∀ (level g shift vs ws : ℕ) (s : MachineState),
    s.pc=address K scheme 1 → Progress L level g (2^depth) shift vs ws s →
    0<g → g*2^depth=L.halfPrecision → level+2^depth ≤ L.halfPrecision+1 →
    SourcePositions L level vs ws →
    ∃ ticks t,execute (stoppedProgram K scheme) ticks s=some t ∧ Halted (stoppedProgram K scheme) t ∧
      t.pc=address K scheme 11 ∧ ticks ≤ tailClock K q R L depth level g shift vs ws ∧ RootCached L t ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L t.memory col.val k=
          NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L s.memory col.val k+
            (sourcePackedLeaf (currentLayout L g (2^depth) shift vs ws) s.memory col).coeff k) ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      (∀ i,27000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  induction depth with
  | zero =>
    intro level g shift vs ws s hp hc hg hm hl hs
    have hStop:=terminal_stops L.alpha g L.halfPrecision v.cutoff_fits hm
    dsimp only [pow_zero,tailClock]
    exact NLAFFTClientBatchedCoreStoppedFinish.finish_execute K scheme hK hq L v level g 1 shift vs ws s hp hc hg
      (by decide) hm (by omega) hs hStop
  | succ d ih =>
    intro level g shift vs ws s hp hc hg hm hl hs
    have hh:=positive_dyadic d
    by_cases hRun : 2*g<L.alpha
    · have hc' : Progress L level g (2*2^d) shift vs ws s := by
        simpa only [dyadic_half] using hc
      have hm' : g*(2*2^d)=L.halfPrecision := by simpa only [dyadic_half] using hm
      have hl' : level+2*2^d ≤ L.halfPrecision+1 := by simpa only [dyadic_half] using hl
      obtain ⟨ti,u,ei,pu,ci,cu,ui,mi,ii,ri⟩:=NLAFFTClientBatchedCoreStoppedIteration.iteration_execute
        K scheme hK hq L v level g (2^d) shift vs ws s hp hc' hg hh hm' hRun (by omega) hs
      have hmNext:=dyadic_mass_next g d L.halfPrecision hm
      have hlNext:=level_budget_next level (2^d) L.halfPrecision hh hl'
      obtain ⟨tf,t,ef,halt,pt,cf,ct,uf,mf,ij,rj⟩:=ih (level+1) (2*g) (shift+2^d)
        (slotLeft L (level+1)) (slotRight L (level+1)) u pu cu (by omega) hmNext hlNext
          (child_positions L level)
      refine ⟨ti+tf,t,?_,halt,pt,?_,ct,?_,?_,?_,?_⟩
      · rw [execute_add,ei,Option.bind_some]
        exact ef
      · rw [tailClock,if_pos hRun]
        omega
      · intro col k hk
        have he:=congrArg (fun N : ℕ =>
          (sourcePackedLeaf (currentLayout L g N shift vs ws) s.memory col).coeff k) (dyadic_half d)
        exact (uf col k hk).trans ((ui col k hk).trans (congrArg
          (fun z : ℂ => NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L s.memory col.val k+z) he.symm))
      · intro z hz
        exact (mf z hz).trans (mi z hz)
      · intro i hi
        exact (ij i hi).trans (ii i hi)
      · intro i hi
        exact (rj i hi).trans (ri i hi)
    · obtain ⟨ticks,t,et,halt,pt,ct,ht,ut,mt,it,rt⟩:=NLAFFTClientBatchedCoreStoppedFinish.finish_execute
        K scheme hK hq L v level g (2^(d+1)) shift vs ws s hp hc hg (positive_dyadic (d+1)) hm
          (by have hh':=positive_dyadic (d+1);omega) hs hRun
      refine ⟨ticks,t,et,halt,pt,?_,ht,ut,mt,it,rt⟩
      rw [tailClock,if_neg hRun]
      exact ct

end NLAFFTClientBatchedCoreStoppedLoop
