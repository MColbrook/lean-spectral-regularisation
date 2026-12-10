module

public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimeExecutionWork
public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimeMeaningWork

@[expose] public section

/-! One fixed actual initial old-pole runtime before all input dimensions
and states. Every scalar, normalized q, core, ordinary direction product,
outer, B copy/AXPY and low ABI publication is produced by executed code.
This is a component endpoint, not the iteration/Main/Comparator theorem. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialRuntimeRoot
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARootOldPoleInitialRuntimeProgram NLARootOldPoleInitialRuntimeExecution
  NLARootOldPoleInitialRuntimePipeline NLARootOldPoleInitialRuntimePublication
  NLARootOldPoleInitialRuntimeMeaning NLARootOldPoleInitialRuntime

theorem result_pc_transfer {q R : ℕ} {initial final : MachineState}
    (h : Result q R initial final) (pc : ℕ) : Result q R initial {final with pc:=pc} := by exact {h with}

theorem clock_bound (n coefficient ticks : ℕ)
    (ht : ticks ≤ (coefficient+2900)*(n+1)^2) : ticks+24 ≤ (coefficient+3000)*(n+1)^2 := by
  nlinarith only [ht,Nat.zero_le n,Nat.zero_le (n*n)]

theorem initialRuntimeProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (initial : MachineState) (hp : initial.pc=0) (hn : 2 ≤ initial.indices 0)
    (hL : 1 ≤ initial.indices 91010) (hd : 0 < initial.registers 90000) (hr : 0 < initial.registers 106180)
    (hX : initial.indices 91088+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hY : initial.indices 91089+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hB : initial.indices 91086+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (_hLambda : initial.indices 91081+2*initial.indices 0 ≤ initial.indices 31) :
    ∃ ticks final,execute (initialRuntimeProgram scheme) ticks initial=some final ∧
      Halted (initialRuntimeProgram scheme) final ∧
      ticks ≤ (NLARootOldPoleOuterProduct.coefficient q R+3000)*(initial.indices 0+1)^2 ∧
      Result q R initial final := by
  obtain ⟨ticks,updated,saved,scalar,flat,core,direction,outer,hPrefix,hPipeline,ht⟩:=
    execution_correct scheme hq initial (by omega) hL hd hr hX hY hB
  have hPublish:=program_correct publishAssignments {updated with pc:=0} rfl
  have hTail:ChainExecution [program publishAssignments] updated (23+1+0) (published updated):=
    .cons _ _ updated (published updated) (published updated) 23 0
      hPublish.1 hPublish.2.1 (.nil (published updated))
  have hTrace:ChainExecution (sources scheme) initial (ticks+24) (published updated):=by
    simpa [executionSources,sources] using
      NLARootSeedTriangularJoin.chain_append hPrefix [program publishAssignments] (published updated) (23+1+0) hTail
  have hResult:=published_result hPipeline hX hY hB
  exact ⟨ticks+24,{published updated with pc:=size scheme},chain_executes scheme hTrace hp,
    program_halted scheme _ rfl,clock_bound _ _ _ ht,result_pc_transfer hResult (size scheme)⟩

theorem exists_fixed_initial_old_pole_runtime {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (hq : 2 ≤ q) :
    ∃ p : Program,∀ initial : MachineState,initial.pc=0 → 2 ≤ initial.indices 0 →
      1 ≤ initial.indices 91010 → 0 < initial.registers 90000 → 0 < initial.registers 106180 →
      initial.indices 91088+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31 →
      initial.indices 91089+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31 →
      initial.indices 91086+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31 →
      initial.indices 91081+2*initial.indices 0 ≤ initial.indices 31 →
      ∃ ticks final,execute p ticks initial=some final ∧ Halted p final ∧
        ticks ≤ (NLARootOldPoleOuterProduct.coefficient q R+3000)*(initial.indices 0+1)^2 ∧
        Result q R initial final := by
  exact ⟨initialRuntimeProgram scheme,initialRuntimeProgram_correct scheme hq⟩

end NLARootOldPoleInitialRuntimeRoot
end
