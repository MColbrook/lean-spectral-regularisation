module

public import SpectralRegularisation.Implementation.LocalIterationImplicitRootReadyWork

@[expose] public section

/-! Actual seven-stage local iteration consumer. Coefficients, root words,
cache restoration, every transfer and the exact root clock are conclusions.
No roots, supplied polynomial, SourceData or execution trace is an input. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationImplicitReference
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLANaturalIndexCode NLAUniformMatrixScheduler
  NLALocalIterationImplicitReference NLALocalIterationCharpolyRootProgram
  NLALocalIterationCharpolyRootCache NLALocalIterationImplicitRootReady
open scoped BigOperators

structure Result (initial final : MachineState) : Prop where
  dimension : final.indices 0=order initial
  width : final.indices 1=width initial
  precision : final.indices 4500=bits initial
  metadata : ∀ i,15 <= i → i <= 30 → final.indices i=initial.indices i
  delta : final.registers 89=initial.registers 89
  coefficient_pointer : final.indices 96080=frontier initial
  coefficient_end : final.indices 96082=frontier initial+2*(order initial+1)
  nodes_pointer : final.indices 96081=rootArena initial
  root_pointer : final.indices 91051=final.indices 96081
  frontier : final.indices 31=final.indices 96081+2*order initial
  published_frontier : final.indices 96083=final.indices 31
  coefficients : ∀ j,j < order initial+1 →
    readComplex final.memory (final.indices 96080) j=(currentMatrix initial).charpoly.coeff j
  roots : ∃ values : Fin (order initial) → ℂ,
    (∀ j (hj : j < order initial),
      readComplex final.memory (final.indices 96081) j=2*values ⟨j,hj⟩) ∧
    (∀ i,‖2*values i‖ <= 5/2) ∧
    NLARootResidualCover.coefficientNorm
      ((currentMatrix initial).charpoly-(∏ i,(X-C (2*values i)))) <=
        (2:ℝ)^order initial*(1/2:ℝ)^bits initial
  memory_prefix : ∀ x,x < NLALocalIterationImplicitReference.frontier initial →
    final.memory x=initial.memory x
  index_frame : ∀ i,49200 <= i → i ≠ 91051 →
    (i < 93000 ∨ 93100 <= i) → (i < 96000 ∨ 96100 <= i) →
    final.indices i=initial.indices i
  real_frame : ∀ i,6200 <= i → i ≠ 97089 → final.registers i=initial.registers i

theorem charpolyRootProgram_correct (initial : MachineState) (hpc : initial.pc=0)
    (hStored : StoredReference initial) :
    ∃ ticks final,execute charpolyRootProgram ticks initial=some final ∧
      Halted charpolyRootProgram final ∧ final.pc=charpolySize ∧ Result initial final ∧
      (ticks:ℝ) <= charpolyTimeBudget initial := by
  obtain ⟨tc,ready,hPrefix,hReady,htC⟩:=prepare initial hStored
  let p:ℂ[X]:=(currentMatrix initial).charpoly
  obtain ⟨tr,root,heRoot,hhRoot,hpRoot,hRoot,htRoot⟩:=
    NLARootSeedNormalizedRootExecution.seedRootProgram_correct (order initial) (bits initial)
      (by have:=hStored.dimension;omega) hStored.precision p (Matrix.charpoly_monic _)
      (by simp only [p,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin])
      (by intro z hz;exact (NLASpectralBounds.charpoly_root_norm_le_matrix_norm _ z hz).trans hStored.current_norm)
      {ready with pc:=0} rfl hReady.dimension hReady.precision
      (by rw [hReady.input_pointer,hReady.frontier])
      hReady.coefficients
  have cRoot : Cache initial root := hReady.cache.transfer (by
    intro i hi
    exact hRoot.index_frame i (by have:=hi.1;omega) (by have:=hi.1;omega)
      (Or.inr (by have:=hi.1;omega)))
  have cRoot0 : Cache initial {root with pc:=0} := cRoot.pc_transfer initial.pc 0
  let restored:=run restoreAssignments {root with pc:=0}
  obtain ⟨heRestore,hhRestore,hpRestore⟩:=program_correct restoreAssignments {root with pc:=0} rfl
  obtain ⟨hFinal0,hFinal1,hFinalBits,hPublishNodes,hPublishEnd⟩:=restore_values cRoot0
  let raw:=restoredReal {restored with pc:=0}
  obtain ⟨heReal,hhReal⟩:=restoreReal_correct {restored with pc:=0} rfl
  let ticks:=tc+39+(tr+1+(21+1+(1+1+0)))
  have hTail : ChainExecution [
      NLARootSeedNormalizedRootProgram.seedRootProgram,program restoreAssignments,restoreRealProgram]
      ready (tr+1+(21+1+(1+1+0))) raw :=
    ChainExecution.cons _ _ _ _ _ _ _ heRoot hhRoot
      (ChainExecution.cons _ _ _ _ _ _ _ heRestore hhRestore
      (ChainExecution.cons _ _ _ _ _ _ _ heReal hhReal (ChainExecution.nil raw)))
  have hTrace : ChainExecution sources initial ticks raw := chain_append hPrefix hTail
  let final:MachineState:={raw with pc:=charpolySize}
  have heAll : execute charpolyRootProgram ticks initial=some final :=
    NLALocalIterationCharpolyRootProgram.chain_executes initial raw ticks hpc hTrace
  have hmFinal : final.memory=root.memory := run_memory restoreAssignments {root with pc:=0}
  have hArena : NLARootCirclePreparationProgram.workspaceEnd 2 (order initial) (ready.indices 31)=rootArena initial := by
    rw [hReady.frontier]
    rfl
  have hOut : root.indices 91051=rootArena initial := hRoot.output.trans hArena
  have hFinalNodes : final.indices 96081=rootArena initial := hPublishNodes.trans hOut
  have hFinalRoot : final.indices 91051=rootArena initial :=
    (restore_high_frame {root with pc:=0} 91051 (by decide) (by decide) (by decide)).trans hOut
  have hFinalFront : final.indices 31=rootArena initial+2*order initial := by
    change restored.indices 31=_
    rw [restore_frontier,hRoot.frontier,hOut]
  have hRoot80 : root.indices 96080=frontier initial :=
    (hRoot.index_frame 96080 (by decide) (by decide) (by decide)).trans hReady.coefficient_pointer
  have hRoot82 : root.indices 96082=frontier initial+2*(order initial+1) :=
    (hRoot.index_frame 96082 (by decide) (by decide) (by decide)).trans hReady.coefficient_end
  have hFinal80 : final.indices 96080=frontier initial :=
    (restore_high_frame {root with pc:=0} 96080 (by decide) (by decide) (by decide)).trans hRoot80
  have hFinal82 : final.indices 96082=frontier initial+2*(order initial+1) :=
    (restore_high_frame {root with pc:=0} 96082 (by decide) (by decide) (by decide)).trans hRoot82
  have hReadyFront : frontier initial ≤ ready.indices 31 := by rw [hReady.frontier];omega
  have hFinalMetadata : ∀ i,15 ≤ i → i ≤ 30 → final.indices i=initial.indices i := by
    intro i hi hj
    change (run restoreAssignments {root with pc:=0}).indices i=initial.indices i
    exact restore_metadata cRoot0 i hi hj
  refine ⟨ticks,final,heAll,program_halted final rfl,rfl,?_,?_⟩
  · refine ⟨hFinal0,hFinal1,hFinalBits,hFinalMetadata,?_,hFinal80,hFinal82,
      hFinalNodes,hFinalRoot.trans hFinalNodes.symm,?_,?_,?_,?_,?_,?_,?_⟩
    · change (restoredReal {restored with pc:=0}).registers 89=initial.registers 89
      simp only [restoredReal,Function.update_self]
      rw [congrFun (run_reals restoreAssignments {root with pc:=0}) 97089,
        hRoot.real_frame 97089 (by decide)]
      exact hReady.saved_delta
    · rw [hFinalFront,hFinalNodes]
    · exact hPublishEnd.trans ((restore_frontier {root with pc:=0}).symm)
    · intro j hj
      rw [hFinal80,hmFinal]
      have hBefore : readComplex root.memory (frontier initial) j=
          readComplex ready.memory (frontier initial) j := by
        simp only [readComplex]
        rw [hRoot.memory_prefix _ (by rw [hReady.frontier];omega),
          hRoot.memory_prefix _ (by rw [hReady.frontier];omega)]
      rw [hBefore]
      simpa only [hReady.input_pointer] using hReady.coefficients j hj
    · obtain ⟨values,hRead,hNorm,hError⟩:=hRoot.nodes
      refine ⟨values,?_,hNorm,hError⟩
      intro j hj
      rw [hFinalNodes,hmFinal,←hOut]
      exact hRead j hj
    · intro x hx
      rw [hmFinal]
      exact (hRoot.memory_prefix x (hx.trans_le hReadyFront)).trans (hReady.memory_prefix x hx)
    · intro i hi h91051 h93 h96
      change restored.indices i=initial.indices i
      exact (restore_high_frame {root with pc:=0} i hi (by omega) (by omega)).trans
        ((hRoot.index_frame i (by omega) h91051 h93).trans (hReady.index_frame i hi h96))
    · intro i hi h97089
      change (restoredReal {restored with pc:=0}).registers i=initial.registers i
      have h89 : i ≠ 89 := by omega
      simp only [restoredReal,Function.update_of_ne h89]
      exact (congrFun (run_reals restoreAssignments {root with pc:=0}) i).trans
        ((hRoot.real_frame i hi).trans (hReady.real_frame i (by omega) h97089))
  · have hRootClock : (tr:ℝ) ≤
        (NLARootCirclePreparationExecution.preparationClock 2 (order initial):ℝ)+
        NLARootRecursionLogBudget.rootCoefficient*NLARootRecursionPositiveMass.weight (order initial)*
          (NLARootRecursionLogSize.inputLog (order initial) (bits initial) (rootArena initial):ℝ)^12+
        11*(order initial:ℝ)+77 := by
      simpa only [hArena] using htRoot
    dsimp [ticks,charpolyTimeBudget,NLALocalIterationCharpolyRootProgram.timeBudget]
    push_cast
    linarith

end NLALocalIterationImplicitReference
end

