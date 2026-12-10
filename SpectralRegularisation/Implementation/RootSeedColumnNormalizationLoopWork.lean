module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationLoopDataWork

@[expose] public section

/-! The complete ordinary all-column loop. Every row normalization, reciprocal
division, dual update and factor store is executed; no trace is an input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationLoop
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
  NLARootSeedColumnNormalizationProgram NLARootSeedColumnNormalizationState
  NLARootSeedColumnNormalizationFixed NLARootSeedColumnNormalizationLoopData

structure Result (n source output dual factors : ℕ) (initial final : MachineState) : Prop
    extends Fixed n source output dual factors final where
  counter : final.indices 103003=n
  factor_positive : ∀ k,k < n → 0 < final.memory (factors+2*k)
  factor_imaginary : ∀ k,k < n → final.memory (factors+2*k+1)=0
  right_words : ∀ k,k < n → ∀ i,i < n → readComplex final.memory (output+2*n*k) i=
    readComplex initial.memory (source+2*n*k) i/((final.memory (factors+2*k):ℝ):ℂ)
  dual_words : ∀ k,k < n → ∀ i,i < n → readComplex final.memory (dual+2*n*k) i=
    ((final.memory (factors+2*k):ℝ):ℂ)*readComplex initial.memory (dual+2*n*k) i
  norm_window : ∀ k,k < n →
    (8/9:ℝ) ≤ Real.sqrt (NLAVectorSquaredSumProgram.value n 1 (output+2*n*k) final.memory) ∧
    Real.sqrt (NLAVectorSquaredSumProgram.value n 1 (output+2*n*k) final.memory) ≤ 1
  memory : ∀ a,(a < output ∨ output+2*n*n ≤ a) → (a < dual ∨ dual+2*n*n ≤ a) →
    (a < factors ∨ factors+2*n ≤ a) → final.memory a=initial.memory a
  indices : ∀ i,90000 ≤ i → (i < 103000 ∨ 104000 ≤ i) → final.indices i=initial.indices i
  reals : ∀ i,79 ≤ i → final.registers i=initial.registers i

theorem loop_tick_add_bound (n remaining rowTicks tailTicks : ℕ)
    (hRow : rowTicks ≤ 97*n+138) (hTail : tailTicks ≤ remaining*(97*n+139)+1) :
    1+rowTicks+tailTicks ≤ (remaining+1)*(97*n+139)+1 := by nlinarith

theorem whole_tick_bound (n ticks : ℕ) (ht : ticks ≤ n*(97*n+139)+1) :
    6+ticks ≤ 300*(n+1)^2 := by nlinarith

theorem loop_remaining (remaining j n source output dual factors : ℕ) (initial s : MachineState)
    (h : Invariant n source output dual factors j initial s) (hCount : j+remaining=n)
    (hSource : source+2*(n*n) ≤ output)
    (hOD : output+2*(n*n) ≤ dual) (hDF : dual+2*(n*n) ≤ factors)
    (hPositive : ∀ k,k < n → 0 < NLAVectorSquaredSumProgram.value n 1 (source+2*n*k) initial.memory) :
    ∃ ticks final,execute rowsProgram ticks s=some final ∧ final.pc=address 8 ∧
      ticks ≤ remaining*(97*n+139)+1 ∧ Result n source output dual factors initial final := by
  induction remaining generalizing j s with
  | zero =>
    have hj : j=n := by omega
    let final : MachineState:={s with pc:=address 8}
    refine ⟨1,final,?_,rfl,by omega,?_⟩
    · simpa [final,h.counter,h.count,hj] using guard_execution s h.pc
    · refine {
        toFixed:=h.toFixed.transfer (fun _ _ => rfl)
        counter:=?_
        factor_positive:=?_
        factor_imaginary:=?_
        right_words:=?_
        dual_words:=?_
        norm_window:=?_
        memory:=?_
        indices:=h.indices
        reals:=h.reals}
      · simpa only [hj] using h.counter
      · simpa only [hj] using h.factor_positive
      · simpa only [hj] using h.factor_imaginary
      · simpa only [hj] using h.right_words
      · simpa only [hj] using h.dual_words
      · simpa only [hj] using h.norm_window
      · simpa only [hj] using h.memory
  | succ remaining ih =>
    have hj : j < n := by omega
    let entered : MachineState:={s with pc:=address 2}
    have hg : execute rowsProgram 1 s=some entered := by
      simpa [entered,h.counter,h.count,hj] using guard_execution s h.pc
    have hP : 0 < NLAVectorSquaredSumProgram.value n 1 (source+2*n*j) entered.memory := by
      change 0 < NLAVectorSquaredSumProgram.value n 1 (source+2*n*j) s.memory
      rw [h.source_value hSource hOD hDF j hj]
      exact hPositive j hj
    obtain ⟨tR,mid,heR,hpcR,htR,hR⟩:=NLARootSeedColumnNormalizationRound.row_correct
      n source output dual factors j entered rfl (h.toFixed.transfer (fun _ _ => rfl))
      h.counter hj hSource hOD hDF hP
    have hi:=round_invariant n source output dual factors j initial s mid h hR hpcR hj hSource hOD hDF
    obtain ⟨tTail,final,heTail,hpc,htTail,hFinal⟩:=ih (j+1) mid hi (by omega)
    have heGR:=NLAScalarTrialSelector.execute_trans rowsProgram 1 tR s entered mid hg heR
    have hall:=NLAScalarTrialSelector.execute_trans rowsProgram (1+tR) tTail s mid final heGR heTail
    refine ⟨1+tR+tTail,final,hall,hpc,?_,hFinal⟩
    exact loop_tick_add_bound n remaining tR tTail htR htTail

theorem initial_invariant (n source output dual factors : ℕ) (initial : MachineState)
    (hn : initial.indices 103020=n) (hs : initial.indices 103021=source)
    (ho : initial.indices 103022=output) (hd : initial.indices 103023=dual)
    (hf : initial.indices 103024=factors) :
    Invariant n source output dual factors 0 initial (callResult 0 1 (run initialAssignments initial)) := by
  rcases initial_values initial with ⟨h0,h1,h2,hj,hw,hN,hS,hO,hD,hF⟩
  have hSaved : Fixed n source output dual factors (run initialAssignments initial) :=
    ⟨hN.trans hn,hS.trans hs,hO.trans ho,hD.trans hd,hF.trans hf,h0,h1,h2,by simpa only [hn] using hw⟩
  have hFixed : Fixed n source output dual factors (callResult 0 1 (run initialAssignments initial)) :=
    hSaved.transfer (fun i _ => congrFun
      (NLARootSeedColumnNormalizationRound.call_indices 0 1 (run initialAssignments initial)) i)
  refine {
    toFixed:=hFixed
    pc:=rfl
    counter:=hj
    factor_positive:=?_
    factor_imaginary:=?_
    right_words:=?_
    dual_words:=?_
    norm_window:=?_
    memory:=?_
    indices:=?_
    reals:=?_}
  · intro k hk;omega
  · intro k hk;omega
  · intro k hk;omega
  · intro k hk;omega
  · intro k hk;omega
  · intro a _ _ _
    exact congrFun (run_memory initialAssignments initial) a
  · intro i hi hout
    exact initial_frame initial i hi hout
  · intro i hi;rfl

theorem rowsProgram_correct (n source output dual factors : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hn : initial.indices 103020=n) (hs : initial.indices 103021=source)
    (ho : initial.indices 103022=output) (hd : initial.indices 103023=dual)
    (hf : initial.indices 103024=factors)
    (hSource : source+2*(n*n) ≤ output)
    (hOD : output+2*(n*n) ≤ dual) (hDF : dual+2*(n*n) ≤ factors)
    (hPositive : ∀ k,k < n → 0 < NLAVectorSquaredSumProgram.value n 1 (source+2*n*k) initial.memory) :
    ∃ ticks final,execute rowsProgram ticks initial=some final ∧ Halted rowsProgram final ∧
      final.pc=address 8 ∧ ticks ≤ 300*(n+1)^2 ∧ Result n source output dual factors initial final := by
  let saved:=run initialAssignments initial
  let ready:=callResult 0 1 saved
  have hSame : {initial with pc:=0}=initial := by cases initial;simp_all
  have hInit:=program_correct initialAssignments initial hp
  have hLen : initialAssignments.length=5 := by decide
  have heInit : execute rowsProgram 6 initial=some ready :=
    execute_call 0 1 (program initialAssignments) (by decide) rfl initial saved
      (by simpa [address] using hp) 5 (by simpa only [hSame,hLen] using hInit.1) hInit.2.1
  have hi:=initial_invariant n source output dual factors initial hn hs ho hd hf
  obtain ⟨ticks,final,he,hpc,ht,hFinal⟩:=loop_remaining n 0 n source output dual factors initial ready
    hi (by omega) hSource hOD hDF hPositive
  have hall:=NLAScalarTrialSelector.execute_trans rowsProgram 6 ticks initial ready final heInit he
  exact ⟨6+ticks,final,hall,program_halted final hpc,hpc,whole_tick_bound n ticks ht,hFinal⟩

end NLARootSeedColumnNormalizationLoop
end
