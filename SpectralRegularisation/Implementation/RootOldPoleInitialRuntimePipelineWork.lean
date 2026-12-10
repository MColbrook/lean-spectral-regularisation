module

public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimeCacheWork
public import SpectralRegularisation.Implementation.RootOldPoleInitialScalarExecutionWork

@[expose] public section

/-! Internal historical stage results, constructed by the actual fixed
execution. Geometry has no scalar table, inverse or norm assumptions. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialRuntimePipeline
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootOldPoleInitialRuntimeProgram NLARootOldPoleInitialRuntimeCache
  NLARootOldPoleInitialRuntime

structure Pipeline (q R : ℕ) (initial saved scalar flat core direction outer updated : MachineState) : Prop where
  save : saved=run saveAssignments {initial with pc:=0}
  scalar_result : NLARootOldPoleInitialScalar.Result {saved with pc:=0} scalar
  flat_result : NLARootSeedFlatVector.Result {scalar with pc:=0} flat
  core_eq : core=NLARootOldPoleCoreScalar.computed {flat with pc:=0}
  direction_result : NLARootOldPoleDirectionProducts.Result {core with pc:=0} direction
  outer_result : NLARootOldPoleOuterAllocated.Result q R {direction with pc:=0} outer
  update_result : NLARootOldPoleUpdateExecution.Result {outer with pc:=0} updated

variable {q R : ℕ} {initial saved scalar flat core direction outer updated : MachineState}

theorem Pipeline.saved_dimension (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    saved.indices 0=initial.indices 0 := by
  rw [h.save]
  exact save_frame {initial with pc:=0} 0 (by left;decide)

theorem Pipeline.scalar_dimension (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    scalar.indices 0=initial.indices 0 := h.scalar_result.dimension.trans h.saved_dimension

theorem Pipeline.flat_dimension (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    flat.indices 0=initial.indices 0 := h.flat_result.dimension.trans h.scalar_dimension

theorem Pipeline.core_dimension (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    core.indices 0=initial.indices 0 := by
  rw [h.core_eq]
  exact (NLARootOldPoleCoreScalar.computed_index_frame {flat with pc:=0} 0
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.flat_dimension

theorem Pipeline.direction_dimension (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    direction.indices 0=initial.indices 0 := h.direction_result.dimension.trans h.core_dimension

theorem Pipeline.outer_dimension (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    outer.indices 0=initial.indices 0 := h.outer_result.dimension.trans h.direction_dimension

theorem Pipeline.dimension (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    updated.indices 0=initial.indices 0 := h.update_result.dimension.trans h.outer_dimension

theorem Pipeline.saved_frontier (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    saved.indices 31=initial.indices 31 := by
  rw [h.save]
  exact save_frame {initial with pc:=0} 31 (by left;decide)

theorem Pipeline.scalar_frontier (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    scalar.indices 31=initial.indices 31 :=
  (h.scalar_result.indices 31 (by decide) (by decide) (by decide)).trans h.saved_frontier

theorem Pipeline.flat_frontier (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    flat.indices 31=initial.indices 31+4*initial.indices 0 := by
  rw [h.flat_result.frontier,h.flat_result.end_pointer]
  exact congrArg₂ (fun a b=>a+4*b) h.scalar_frontier h.scalar_dimension

theorem Pipeline.core_frontier (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    core.indices 31=initial.indices 31+4*initial.indices 0+2 := by
  rw [h.core_eq]
  exact (NLARootOldPoleCoreScalar.computed_core {flat with pc:=0}).2.1.trans
    (congrArg (fun a=>a+2) h.flat_frontier)

theorem Pipeline.direction_frontier (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    direction.indices 31=initial.indices 31+2*(initial.indices 0*initial.indices 0)+8*initial.indices 0+2 := by
  rw [h.direction_result.frontier,h.direction_result.end_pointer]
  change core.indices 31+2*(core.indices 0*core.indices 0)+4*core.indices 0=_
  rw [h.core_frontier,h.core_dimension]
  omega

theorem Pipeline.outer_frontier (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    outer.indices 31=newMatrixPointer q R (initial.indices 0) (initial.indices 31) := by
  rw [h.outer_result.frontier,h.outer_result.end_pointer]
  change NLARootOldPoleOuterLayout.endPointer q R (direction.indices 0) (direction.indices 31)=_
  rw [h.direction_dimension,h.direction_frontier]
  unfold NLARootOldPoleOuterLayout.endPointer NLARootOldPoleOuterLayout.paddingCost newMatrixPointer
  ring

theorem Pipeline.frontier (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    updated.indices 31=arenaEnd q R (initial.indices 0) (initial.indices 31) := by
  rw [h.update_result.frontier,h.update_result.end_pointer]
  change NLARootOldPoleUpdateCode.endPointer (outer.indices 0) (outer.indices 31)=_
  rw [h.outer_dimension,h.outer_frontier]
  unfold NLARootOldPoleUpdateCode.endPointer newMatrixPointer arenaEnd
  ring

theorem Pipeline.frontier_order (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    initial.indices 31 ≤ scalar.indices 31 ∧ scalar.indices 31 ≤ flat.indices 31 ∧
      flat.indices 31 ≤ core.indices 31 ∧ core.indices 31 ≤ direction.indices 31 ∧
      direction.indices 31 ≤ outer.indices 31 ∧ outer.indices 31 ≤ updated.indices 31 := by
  rw [h.scalar_frontier,h.flat_frontier,h.core_frontier,h.direction_frontier,h.outer_frontier,h.frontier]
  unfold newMatrixPointer arenaEnd
  omega

end NLARootOldPoleInitialRuntimePipeline
end
