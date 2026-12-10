module

public import SpectralRegularisation.Implementation.RootCirclePreparationPrefixWork
public import SpectralRegularisation.Implementation.RootCirclePreparationTailWork

@[expose] public section

/-! Complete ordinary-input forward normalization and arbitrary caller.
All eleven source executions, powers, polynomial words, addresses and charged
returns are derived. The whole endpoint accepts only original polynomial
words, centre/radius and genuine degree/monicity/layout promises.
It prepares the actual input to factor recovery, not a whole root algorithm. -/
noncomputable section
set_option autoImplicit false
namespace NLARootCirclePreparationExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAUniformMatrixScheduler NLARootCirclePreparationProgram NLARootCirclePreparationData
  NLARootCirclePreparationPrefix NLARootCirclePreparationTail NLARootCircleNormalizationMath

def preparationClock (radix m : ℕ) : ℕ :=
  NLATaylorTranslationExecution.clock radix m+30*(m+1)+13*Nat.clog 2 (m+1)+86

structure Output (radix m source arena : ℕ) (centre : ℂ) (radius : ℝ) (p : ℂ[X])
    (initial final : MachineState) : Prop where
  degree_arg : final.indices 32000=m
  source_arg : final.indices 32002=arena
  arena_arg : final.indices 32003=workspaceEnd radix m arena
  count : final.indices 0=m
  output_arg : final.indices 16=arena
  frontier_arg : final.indices 17=workspaceEnd radix m arena
  normal_monic : (normalizedCircle m centre radius p).Monic
  normal_degree : (normalizedCircle m centre radius p).natDegree=m
  normal_words : ∀ j < m+1,readComplex final.memory arena j=(normalizedCircle m centre radius p).coeff j
  original_words : ∀ j < m+1,readComplex final.memory source j=p.coeff j
  inverse_radius : final.registers 6103=radius⁻¹
  inverse_power : final.registers 6104=(radius⁻¹)^m
  memory_frame : ∀ x,x < arena ∨ workspaceEnd radix m arena ≤ x → final.memory x=initial.memory x
  index_frame : ∀ i,3610 ≤ i → i∉indexScratch → final.indices i=initial.indices i
  real_frame : ∀ i,6200 ≤ i → final.registers i=initial.registers i
  circle_frame : ∀ i ∈ [6100,6101,6102],final.registers i=initial.registers i

theorem Output.pc_transfer {radix m source arena : ℕ} {centre : ℂ} {radius : ℝ} {p : ℂ[X]}
    {initial final : MachineState} (h : Output radix m source arena centre radius p initial final)
    (inputPC outputPC : ℕ) :
    Output radix m source arena centre radius p {initial with pc:=inputPC} {final with pc:=outputPC} := by
  exact ⟨h.degree_arg,h.source_arg,h.arena_arg,h.count,h.output_arg,h.frontier_arg,
    h.normal_monic,h.normal_degree,h.normal_words,h.original_words,h.inverse_radius,h.inverse_power,
    h.memory_frame,h.index_frame,h.real_frame,h.circle_frame⟩

theorem chain_append {left : List Program} {initial middle : MachineState} {ticks : ℕ}
    (h : ChainExecution left initial ticks middle) :
    ∀ {right : List Program} {final : MachineState} {more : ℕ},ChainExecution right middle more final →
      ChainExecution (left++right) initial (ticks+more) final := by
  induction h with
  | nil s =>
    intro right final more hRight
    simpa using hRight
  | cons source rest input mid output t tailTicks first halted tail ih =>
    intro right final more hRight
    have hTail:=ih hRight
    have hAll:=ChainExecution.cons source (rest++right) input mid final t (tailTicks+more) first halted hTail
    simpa only [List.cons_append,Nat.add_assoc] using hAll

theorem sources_append (radix : ℕ) : prefixSources radix++tailSources=preparationSources radix := rfl

theorem preparationProgram_correct (radix m source arena : ℕ) (hRadix : 2 ≤ radix)
    (p : ℂ[X]) (centre : ℂ) (radius : ℝ) (hr : 0 < radius)
    (hMonic : p.Monic) (hDegree : p.natDegree=m) (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=0)
    (hM : initial.indices 32000=m) (hSource : initial.indices 32002=source)
    (hArena : initial.indices 32003=arena)
    (hCentre : (⟨initial.registers 6100,initial.registers 6101⟩:ℂ)=centre)
    (hRadius : initial.registers 6102=radius)
    (hWords : ∀ j < m+1,readComplex initial.memory source j=p.coeff j) :
    ∃ ticks final,execute (preparationProgram radix) ticks initial=some final ∧
      Halted (preparationProgram radix) final ∧ final.pc=preparationSize radix ∧
      ticks ≤ preparationClock radix m ∧ Output radix m source arena centre radius p initial final := by
  obtain ⟨tc,copied,hPrefix,hPrefixClock,hCache,hTaylorDegree,hTaylorWords,hPrefixMemory,
    hPrefixIndex,hPrefixReal,hPrefixCircle⟩:=prefix_correct radix m source arena hRadix p centre
      hDegree.le hSeparate initial hM hSource hArena hCentre hWords
  have hRadiusCopied : copied.registers 6102=radius :=
    (hPrefixCircle 6102 (by simp)).trans hRadius
  obtain ⟨ts,result,hTail,hTailClock,hMResult,hSourceResult,hArenaResult,hCountResult,hOutputResult,hFrontResult,
    hNormalWords,hInverse,hInversePower,hTailMemory,hTailIndex,hTailReal,hTailCircle⟩:=
    tail_correct radix m source arena p centre radius hr.ne' hTaylorDegree copied hCache hRadiusCopied hTaylorWords
  have hTrace : ChainExecution (preparationSources radix) initial (tc+ts) result := by
    simpa only [sources_append] using chain_append hPrefix hTail
  let final : MachineState:={result with pc:=preparationSize radix}
  have hInitial : {initial with pc:=0}=initial := by rw [←hpc]
  have hAll : execute (preparationProgram radix) (tc+ts) initial=some final := by
    simpa only [hInitial] using preparation_trace_executes radix initial result (tc+ts) hTrace
  have hCopyEnd : arena+2*(m+1) ≤ workspaceEnd radix m arena := by
    unfold workspaceEnd
    nlinarith
  have hMemory : ∀ x,x < arena ∨ workspaceEnd radix m arena ≤ x → final.memory x=initial.memory x := by
    intro x hx
    have hTailOutside : x < arena ∨ arena+2*(m+1) ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl hx
      · exact Or.inr (hCopyEnd.trans hx)
    exact (hTailMemory x hTailOutside).trans (hPrefixMemory x hx)
  obtain ⟨hNormalMonic,hNormalDegree⟩:=normalizedCircle_monic_degree m centre radius hr.ne' p hMonic hDegree
  refine ⟨tc+ts,final,hAll,preparation_halted radix final rfl,rfl,?_,?_⟩
  · unfold preparationClock
    omega
  · refine ⟨hMResult,hSourceResult,hArenaResult,hCountResult,hOutputResult,hFrontResult,
      hNormalMonic,hNormalDegree,hNormalWords,?_,hInverse,hInversePower,hMemory,?_,?_,?_⟩
    · intro j hj
      have hRead : readComplex final.memory source j=readComplex initial.memory source j :=
        NLAPolynomialPadCopy.readComplex_congr source j
          (hMemory _ (Or.inl (by omega))) (hMemory _ (Or.inl (by omega)))
      exact hRead.trans (hWords j hj)
    · intro i hi hOut
      exact (hTailIndex i hi hOut).trans (hPrefixIndex i hi hOut)
    · intro i hi
      exact (hTailReal i hi).trans (hPrefixReal i hi)
    · intro i hi
      exact (hTailCircle i hi).trans (hPrefixCircle i hi)

theorem preparationProgram_in_caller (before after : Program) (stop : Instruction)
    (radix m source arena : ℕ) (hRadix : 2 ≤ radix)
    (p : ℂ[X]) (centre : ℂ) (radius : ℝ) (hr : 0 < radius)
    (hMonic : p.Monic) (hDegree : p.natDegree=m) (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=before.length)
    (hM : initial.indices 32000=m) (hSource : initial.indices 32002=source)
    (hArena : initial.indices 32003=arena)
    (hCentre : (⟨initial.registers 6100,initial.registers 6101⟩:ℂ)=centre)
    (hRadius : initial.registers 6102=radius)
    (hWords : ∀ j < m+1,readComplex initial.memory source j=p.coeff j) :
    ∃ ticks final,execute (embedProgram before (preparationProgram radix) after stop) ticks initial=some final ∧
      (embedProgram before (preparationProgram radix) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+preparationSize radix ∧ ticks ≤ preparationClock radix m ∧
      Output radix m source arena centre radius p initial final := by
  obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hOutput⟩:=preparationProgram_correct radix m source arena
    hRadix p centre radius hr hMonic hDegree hSeparate {initial with pc:=0} rfl hM hSource hArena hCentre hRadius hWords
  have hStart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hAll:=embedProgram_execute before (preparationProgram radix) after stop ticks {initial with pc:=0} result hRun
  rw [hStart] at hAll
  have hOut:=hOutput.pc_transfer initial.pc (before.length+result.pc)
  have hInitial : {{initial with pc:=0} with pc:=initial.pc}=initial := by cases initial;rfl
  rw [hInitial] at hOut
  exact ⟨ticks,relocateState before.length result,hAll,embedProgram_halt_target before _ after stop result hHalt,
    congrArg (before.length+·) hPc,hClock,hOut⟩

end NLARootCirclePreparationExecution
end
