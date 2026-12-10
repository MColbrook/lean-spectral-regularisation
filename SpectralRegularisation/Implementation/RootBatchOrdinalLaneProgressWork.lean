module

public import SpectralRegularisation.Implementation.RootBatchOrdinalTargetProgressWork
public import SpectralRegularisation.Implementation.RootBatchTargetLaneInputsWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentLoopCodeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate
open scoped Matrix.Norms.L2Operator
def originalScaleOK {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (p:Selected D z) (side:Bool) (i:Fin n) (P:ℝ):Prop:=
  isBinaryScale P ∧ 0<P ∧ actualTargetNorm D (z i) (p.rc i) (p.lr i) side/P≤2 ∧ P≤4*actualTargetNorm D (D.μ i) (p.rc i) (p.lr i) side
def originalOutputWord {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (p:Selected D z) (side:Bool) (i:Fin n) (P:ℝ) (k:ℕ):ℂ:=
  orientedAdjugateWord side D (z i) (p.rc i) (p.lr i) k/(P:ℂ)
structure OrdinalLaneProgress {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (p:Selected D z) (lab:ℕ→Fin n)
    (side:Bool) (a b:MachineState) (j:ℕ):Prop where
  ports:∀ k,k∈targetProtectedPorts → k≠143010 → k≠184200 → b.indices k=a.indices k
  outside:∀ x,x<a.indices 125 → OutsideTargetRows (a.indices (sourcePort side 177018)) (a.indices (savedScalePort side)) (if side then s else r) j x → b.memory x=a.memory x
  rows:TargetRowsDone b.memory (a.indices (sourcePort side 177018)) (a.indices (savedScalePort side)) (if side then s else r) j
    (fun k=>originalScaleOK D z p side (lab k)) (fun k=>originalOutputWord D z p side (lab k))
theorem OrdinalLaneProgress.input {n r s m h B j:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {p:Selected D z} {lab:ℕ→Fin n}
    {side:Bool} {a b:MachineState} (cur:OrdinalLaneProgress D z p lab side a b j)
    (src:TargetLaneInputs D z p (fun i:Fin m=>lab i.val) side h B a):
    TargetLaneInputs D z p (fun i:Fin m=>lab i.val) side h B b:=by
  apply src.transport cur.ports
  intro x hx
  have start:=src.layout.guard
  have right:=src.layout.afterRows
  have end':=src.layout.afterScales
  apply cur.outside x (by omega)
  exact ⟨Or.inl (by omega),Or.inl (by omega)⟩
theorem OrdinalLaneProgress.initial {n r s:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {p:Selected D z} (lab:ℕ→Fin n)
    (side:Bool) (a:MachineState):OrdinalLaneProgress D z p lab side a a 0:=
  ⟨fun _ _ _ _=>rfl,fun _ _ _=>rfl,fun j lt=>by omega⟩
end NLARootBatch.Packed
end
