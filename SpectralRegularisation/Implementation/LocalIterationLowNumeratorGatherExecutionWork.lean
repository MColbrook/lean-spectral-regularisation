module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGatherSetupWork

@[expose] public section

/-! One actual original-column gather. Its only separation premise is
the original source span below the old frontier, and the concrete layout
proves the extra strided-gather gap. All d0 and original source aliases
remain allowed. Reuses the checked linear gather word-address identity. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorGatherExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLAPolynomialDegree
open NLALocalIterationLowNumeratorPrologProgram NLALocalIterationLowNumeratorCore
open NLALocalIterationLowNumeratorPrologSSA NLALocalIterationLowNumeratorGatherSetup
open NLALocalIterationLowNumeratorLayout

structure Result (original : MachineState) (j q : ℕ) (initial final : MachineState) : Prop extends Core original j q final where
  words : ∀ i : Fin (original.indices 0),
    readComplex final.memory (NLALocalIterationLowNumeratorLayout.input (original.indices 0) (original.indices 1) (original.indices 31)) i.val=
      readComplex initial.memory (original.indices 15) (i.val*original.indices 1+j)
  memory : ∀ a,a < NLALocalIterationLowNumeratorLayout.input (original.indices 0) (original.indices 1) (original.indices 31) ∨
    NLALocalIterationLowNumeratorLayout.input (original.indices 0) (original.indices 1) (original.indices 31)+2*original.indices 0 <= a →
      final.memory a=initial.memory a
  indices : ∀ i,Outside i → final.indices i=initial.indices i
  registers : ∀ i,83 <= i → final.registers i=initial.registers i

theorem result_output_pc {original initial final : MachineState} {j q : ℕ}
    (h : Result original j q initial final) (pc : ℕ) : Result original j q initial {final with pc:=pc} :=
  ⟨h.toCore.output_pc pc,h.words,h.memory,h.indices,h.registers⟩

theorem gatherChain_correct (original : MachineState) (j q : ℕ) (initial : MachineState)
    (hpc : initial.pc=0) (h : Core original j q initial) (hj : j < original.indices 1)
    (hs : original.indices 15+2*(original.indices 0*original.indices 1) <= original.indices 31) :
    ∃ ticks final,ChainExecution gatherSources initial ticks final ∧
      ticks <= gatherClock (original.indices 0) ∧ Result original j q initial final := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let A:=original.indices 15
  let X:=NLALocalIterationLowNumeratorLayout.input d r F
  let a:=run gatherAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct gatherAssignments {initial with pc:=0} rfl
  obtain ⟨ha,hrows,hcols,hstride,hdstride,hsource,houtput⟩:=gather_values (h.output_pc 0)
  obtain ⟨tg,g,heG,hhG,_,htG,hCopied,_,_,_,_,hmG,hiG,hrG⟩:=
    NLAStridedRowCopyExecution.rowCopyProgram_correct d 1 r 1 (A+2*j) X {a with pc:=0}
      rfl hrows hcols hstride hdstride hsource houtput (by omega) (by decide)
      (Or.inl (source_gather_gap d r F A j hj hs))
  have hg : Core original j q g:=ha.transfer (fun i hi=>hiG i (by have h:=protected_high i hi;omega))
  have hmA : a.memory=initial.memory:=run_memory gatherAssignments {initial with pc:=0}
  have hResult : Result original j q initial g := by
    refine ⟨hg,?_,?_,?_,?_⟩
    · intro i
      have w:=NLALocalIterationLowAdjointGeometry.copied_word d r A X j a.memory g.memory hCopied i
      rwa [hmA] at w
    · intro x hx
      exact (hmG x (by simpa only [Nat.mul_one,Nat.mul_comm] using hx)).trans (congrFun hmA x)
    · intro i hi
      exact (hiG i (by unfold Outside at hi;omega)).trans
        (setup_outside gatherAssignments (by simp [setups]) {initial with pc:=0} i hi)
    · intro i hi
      exact (hrG i (by omega)).trans (congrFun (run_reals gatherAssignments {initial with pc:=0}) i)
  let ticks:=8+1+(tg+1+0)
  have hTrace : ChainExecution gatherSources initial ticks g:=
    .cons _ _ initial a g 8 _ heA hhA (.cons _ [] a g g tg 0 heG hhG (.nil g))
  refine ⟨ticks,g,hTrace,?_,hResult⟩
  dsimp [ticks,gatherClock]
  change tg <= d*(12*1+16)+25 at htG
  omega

theorem gatherProgram_correct (original : MachineState) (j q : ℕ) (initial : MachineState)
    (hpc : initial.pc=0) (h : Core original j q initial) (hj : j < original.indices 1)
    (hs : original.indices 15+2*(original.indices 0*original.indices 1) <= original.indices 31) :
    ∃ ticks final,execute gatherProgram ticks initial=some final ∧ Halted gatherProgram final ∧
      ticks <= gatherClock (original.indices 0) ∧ Result original j q initial final := by
  obtain ⟨ticks,final,ht,hb,hr⟩:=gatherChain_correct original j q initial hpc h hj hs
  exact ⟨ticks,{final with pc:=gatherSize},gather_chain_executes initial final ticks hpc ht,
    gather_halted _ rfl,hb,result_output_pc hr gatherSize⟩

end NLALocalIterationLowNumeratorGatherExecution
end
