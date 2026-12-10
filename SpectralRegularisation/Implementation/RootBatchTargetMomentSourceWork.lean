module

public import SpectralRegularisation.Implementation.RootBatchMomentCountKeepsTargetNormsWork
public import SpectralRegularisation.Implementation.RootBatchFreezeRawNormPointersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace NLARootBatch.Gather
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLAResolventVectorAccuracy
  NLASpectralBounds NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentExecutionData NLANaturalIndexCode
open scoped Matrix.Norms.L2Operator
def targetRawNorm (a:MachineState) (m:ℕ) (side:Bool) (i:ℕ):ℝ:=
  (rowForm m (a.indices (if side then 140015 else 15)) (a.indices (if side then 140016 else 16)) i a.memory).re
structure RealMomentSource {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (pick:Selected D z) (m:ℕ) (a:MachineState):Prop where
  dim:a.indices 0=n
  rad:0<a.registers 106180
  features:a.indices 1=m
  rc:a.indices 15+2*(n*m)≤a.indices 31
  rg:a.indices 16+2*(n*(m*m))≤a.indices 31
  lc:a.indices 140015+2*(n*m)≤a.indices 31
  lg:a.indices 140016+2*(n*(m*m))≤a.indices 31
  nodes:a.indices 113707+2*n≤a.indices 31
  pairing:a.indices 140017+2*n≤a.indices 31
  read:∀ i:Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 113707) i.val=z i
  pair:∀ i:Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i)
  right:∀ i,squaredNormEstimate (targetRawNorm a m false i.val) ‖sourceRight D (z i) (pick.rc i)‖
  left:∀ i,squaredNormEstimate (targetRawNorm a m true i.val) ‖sourceLeft D (z i) (pick.lr i)‖
theorem moment_source_after_pointer_save {n r s m:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z} {a:MachineState}
    (h:RealMomentSource D z pick m a):
    let c:={NLANaturalIndexCode.run freezeNormPointers a with pc:=0}
    RealMomentSource D z pick m c ∧ ∀ side i,targetRawNorm c m side i=targetRawNorm a m side i:=by
  intro c
  obtain ⟨_,_,_,_,mem,reg,ix⟩:=freeze_norm_pointer_values a
  have index (k:ℕ) (bound:k<177003):c.indices k=a.indices k:=ix k bound
  have memory:c.memory=a.memory:=mem
  have registers:c.registers=a.registers:=reg
  have value (side:Bool) (i:ℕ):targetRawNorm c m side i=targetRawNorm a m side i:=by
    cases side
    · change (rowForm m (c.indices 15) (c.indices 16) i c.memory).re=_
      rw [index 15 (by decide), index 16 (by decide), memory];rfl
    · change (rowForm m (c.indices 140015) (c.indices 140016) i c.memory).re=_
      rw [index 140015 (by decide), index 140016 (by decide),memory];rfl
  refine ⟨⟨(index 0 (by decide)).trans h.dim,?_,(index 1 (by decide)).trans h.features,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,value⟩
  · rw [registers];exact h.rad
  · rw [index 15 (by decide), index 31 (by decide)];exact h.rc
  · rw [index 16 (by decide), index 31 (by decide)];exact h.rg
  · rw [index 140015 (by decide), index 31 (by decide)];exact h.lc
  · rw [index 140016 (by decide), index 31 (by decide)];exact h.lg
  · rw [index 113707 (by decide), index 31 (by decide)];exact h.nodes
  · rw [index 140017 (by decide), index 31 (by decide)];exact h.pairing
  · intro i;rw [memory,index 113707 (by decide)];exact h.read i
  · intro i;rw [memory,index 140017 (by decide)];exact h.pair i
  · intro i;rw [value];exact h.right i
  · intro i;rw [value];exact h.left i
end NLARootBatch.Gather
end
