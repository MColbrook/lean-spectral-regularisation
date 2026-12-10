module

public import SpectralRegularisation.Implementation.QuotientFFTStageExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTStageInnerLoop
open DeterministicSpectralRegularisation
open NLAQuotientFFTStageProgram NLAQuotientFFTStageCalls NLAQuotientFFTStageCached
open NLAQuotientFFTStageGeometry NLAQuotientFFTStageInvariant NLAQuotientFFTStageExecution

theorem inner_loop (leaf : Program) (hLeaf : KernelCorrect leaf)
    (D M g step source output t : ℕ) (initial s : MachineState)
    (hp : s.pc=address leaf 3) (hcap : step*(g*M) ≤ D)
    (hsep : source+bufferWords D M g ≤ output ∨ output+bufferWords D M g ≤ source)
    (ht : t < g) (h : Invariant D M g step source output initial t 0 s) :
    ∃ticks,∃final,execute (stageProgram leaf) ticks s=some final ∧
      final.pc=address leaf 7 ∧ Invariant D M g step source output initial t M final ∧
      ticks ≤ M*(32*D+25)+1 := by
  let Inv:=fun j=>Invariant D M g step source output initial t j
  have hBody : ∀(j : ℕ)(u : MachineState),j < M → u.pc=address leaf 3 →
      u.indices 55207=j → u.indices 55201=M → u.indices 55291=1 → Inv j u →
      ∃ticks,∃v,execute (stageProgram leaf) ticks {u with pc:=address leaf 4}=some v ∧
        ticks ≤ 32*D+23 ∧ v.pc=address leaf 6 ∧ v.indices 55207=j ∧
        v.indices 55201=M ∧ v.indices 55291=1 ∧
        Inv (j+1) (countedLoopBump v 55207 55291 (address leaf 3)) := by
    intro j u hj _ _ _ _ hu
    exact iteration_execution leaf hLeaf D M g step source output t j initial
      {u with pc:=address leaf 4} rfl hcap hsep ht hj
      (pc_invariant D M g step source output t j (address leaf 4) initial u hu)
  obtain ⟨ticks,f,he,hpc,_counter,_limit,_one,hfin,hclock⟩:=
    countedLoop_execution (stageProgram leaf) 55207 55201 55291
      (address leaf 3) (address leaf 4) (address leaf 6) (address leaf 7) M (32*D+23)
      (by decide) (by decide) (guard_inner leaf) (bump_inner leaf) Inv hBody M 0 s
      (by omega) hp h.cached.inner_eq h.cached.width_eq h.cached.one_eq h
  have hFinal : Invariant D M g step source output initial t M f :=
    ⟨cached_transfer D M g step source output t M {f with pc:=address leaf 3} f
      hfin.cached (fun _ _=>rfl),hfin.plus,hfin.minus,hfin.memoryFrame,hfin.indexFrame,hfin.realFrame⟩
  exact ⟨ticks,f,he,hpc,hFinal,by simpa only [Nat.add_assoc] using hclock⟩

end NLAQuotientFFTStageInnerLoop
