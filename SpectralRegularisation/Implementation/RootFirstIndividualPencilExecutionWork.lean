module

public import SpectralRegularisation.Implementation.RootFirstIndividualPencilOutputWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPencilMathWork

@[expose] public section

/-! Actual seven-stage execution. Every argument block,scalar copy and
kernel transfer is charged,including the auxiliary conjugation buffer. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPencil
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

theorem actual_execution (n : ℕ) (initial : MachineState) (hp : initial.pc=0)
    (hn : initial.indices 0=n)
    (hl : initial.indices 120004+2*n ≤ initial.indices 31)
    (hx : initial.indices 110012+2*n ≤ initial.indices 31)
    (hy : initial.indices 110013+2*n ≤ initial.indices 31)
    (hnorm : ∀ i : ℕ,i < n →
      ‖NLAPolynomialDegree.readComplex initial.memory (initial.indices 120004) i‖ ≤ 2) :
    ∃ (ticks pairTicks : ℕ) (conjugated kernel : MachineState),
      execute program ticks initial=some {returned kernel with pc:=size} ∧
      Halted program {returned kernel with pc:=size} ∧ ticks ≤ clock n ∧
      Conjugated n initial conjugated ∧ PairOutput n initial conjugated kernel pairTicks := by
  obtain ⟨tc,conjugated,hPrefix,hcClock,hc⟩:=conjugate_prefix n initial hn hy
  obtain ⟨tk,kernel,hk⟩:=pair_execution n initial conjugated hn hc hl hx hy hnorm
  have hPairSetup:=NLANaturalIndexCode.program_correct pairAssignments {conjugated with pc:=0} rfl
  have hFinish:=NLANaturalIndexCode.program_correct finishAssignments {kernel with pc:=0} rfl
  have hRestore:=restore_correct {finished kernel with pc:=0} rfl
  let tailTicks:=9+1+(tk+1+(29+1+(2+1+0)))
  have hTail : ChainExecution (sources.drop 3) conjugated tailTicks (returned kernel) := by
    have h : ChainExecution [NLANaturalIndexCode.program pairAssignments,
        NLAFFTClientReferenceCauchyPencilPairProgram.pencilProgram 32,
        NLANaturalIndexCode.program finishAssignments,restoreProgram]
        conjugated tailTicks (returned kernel) :=
      .cons _ _ conjugated (paired conjugated) (returned kernel) 9 _ hPairSetup.1 hPairSetup.2.1
        (.cons _ _ (paired conjugated) kernel (returned kernel) tk _ hk.execution hk.halted
          (.cons _ _ kernel (finished kernel) (returned kernel) 29 _ hFinish.1 hFinish.2.1
            (.cons _ [] (finished kernel) (returned kernel) (returned kernel) 2 0
              hRestore.1 hRestore.2 (.nil (returned kernel)))))
    simpa only [sources,List.drop] using h
  have hAll : ChainExecution sources initial (tc+tailTicks) (returned kernel) := by
    have h:=NLARootSeedTriangularJoin.chain_append hPrefix (sources.drop 3)
      (returned kernel) tailTicks hTail
    simpa only [List.take_append_drop] using h
  have he:=NLARootChargedChainEndpoint.chain_executes sources size
    (by simp [sources]) initial (returned kernel) (tc+tailTicks) hp hAll
  refine ⟨tc+tailTicks,tk,conjugated,kernel,he,program_halted _ rfl,?_,hc,hk⟩
  have hKernelClock:=hk.clock
  dsimp only [clock,tailTicks]
  omega

end NLARootFirstIndividualPencil
end
