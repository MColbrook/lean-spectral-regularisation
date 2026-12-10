module

public import SpectralRegularisation.Implementation.RootBatchDirectoryVisibleWork
public import SpectralRegularisation.Implementation.RootBatchCofactorGroupContributionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

theorem GroupVisible.compact {a f : MachineState} (h : GroupVisible a f) (side : Bool) :
    compactRowBase f side=compactRowBase a side :=by
  simp only [compactRowBase,h.panel,h.indices 143010 (by decide),h.indices 143000 (by decide)]

theorem GroupVisible.original {a f : MachineState} (h : GroupVisible a f) (side : Bool) (j : ℕ) :
    originalTerm f side j=originalTerm a side j :=by
  simp only [originalTerm,compactValue,h.compact,h.memory,h.indices 143000 (by decide),h.indices 132754 (by decide)]

theorem GroupVisible.transform {a f : MachineState} (h : GroupVisible a f) (side : Bool) (k : ℕ) :
    transformedCoeff f side k=transformedCoeff a side k :=by
  simp only [transformedCoeff,h.compact,h.memory,h.indices 143000 (by decide),h.indices 132780 (by decide)]

theorem GroupVisible.pending {a f : MachineState} (h : GroupVisible a f) {N b rows w : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (p : PendingThin a N b rows w mat) : PendingThin f N b rows w mat :=by
  have cp (i : Bool) : f.indices (columnPort i)=a.indices (columnPort i):=by apply h.indices;cases i <;> decide
  have bp (i : Bool) : f.indices (biasPort i)=a.indices (biasPort i):=by apply h.indices;cases i <;> decide
  refine ⟨⟨(h.indices _ (by decide)).trans p.parameters.count,(h.indices _ (by decide)).trans p.parameters.height,
    (h.indices _ (by decide)).trans p.parameters.bits,(h.registers _ (by decide)).trans p.parameters.mesh,
    (h.registers _ (by decide)).trans p.parameters.limit,(h.registers _ (by decide)).trans p.parameters.radix,
    (h.registers _ (by decide)).trans p.parameters.place,p.parameters.positive,p.parameters.small,p.parameters.budget⟩,p.entries,?_,?_,?_⟩
  · intro i;rw [cp,h.front];exact p.cs i
  · intro i;rw [bp,h.front];exact p.bs i
  · intro i;rw [cp,bp,h.memory];exact p.resident i

theorem GroupVisible.triangular {a f : MachineState} (h : GroupVisible a f) {N b d rows : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (p : ResidentR a N b d rows mat) : ResidentR f N b d rows mat :=by
  have cp (i : Bool) : f.indices (nextColumn i)=a.indices (nextColumn i):=by apply h.indices;cases i <;> decide
  have bp (i : Bool) : f.indices (nextBias i)=a.indices (nextBias i):=by apply h.indices;cases i <;> decide
  refine ⟨(h.indices _ (by decide)).trans p.count,(h.indices _ (by decide)).trans p.height,
    (h.indices _ (by decide)).trans p.bits,(h.registers _ (by decide)).trans p.mesh,
    (h.registers _ (by decide)).trans p.limit,(h.registers _ (by decide)).trans p.radix,
    (h.registers _ (by decide)).trans p.place,p.positive,p.small,p.budget,p.bounds,?_,?_,?_⟩
  · intro i;rw [cp,h.front];exact p.cs i
  · intro i;rw [bp,h.front];exact p.bs i
  · intro i;rw [cp,bp,h.memory];exact p.data i

theorem GroupVisible.source {a f : MachineState} (h : GroupVisible a f) {rows w : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    {z : ℂ} {poles : ℕ→ℂ} (p : SourceGroupRows a rows w mat z poles) : SourceGroupRows f rows w mat z poles :=by
  obtain ⟨node,nspan,reads,spans,ms,fac⟩:=p
  constructor <;> simp only [h.indices 132750 (by decide),h.indices 132751 (by decide),h.indices 132754 (by decide),
    h.indices 143000 (by decide),thinFactorWord,h.indices 132780 (by decide),h.memory,h.front] <;> assumption
end NLARootBatch.Packed
end
