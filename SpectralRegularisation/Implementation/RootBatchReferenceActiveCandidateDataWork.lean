module

public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalTargetColumnWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSpatialPrefixWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFeatureTableAddressesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

structure ActiveCandidateData {n k r:ℕ} (side:Bool) (x:Fin k→ℂ) (c:Fin r→ℂ) (z:ℂ) (tgt:Fin n)
    (I:GridKey) (T h s maxR B:ℕ) (a:MachineState):Prop where
  dest:a.indices 191411=B
  common:a.indices 191410=maxR
  length:a.indices 190379=s
  rank:a.indices (savedLowRank side)=r
  zero:a.indices 191408=0
  bin:a.indices 191409=0 ∨ a.indices 191409=1
  enabled:a.indices 191409=1 ↔ I∈acceptedKeys x (if side then star z else z) T h
  target:a.indices 190453=tgt.val
  dimension:a.indices 180000=n
  pointRoom:a.indices 113707+2*n≤B
  coefficientRoom:a.indices (savedLowRank side+4)+2*(r*n)≤B
  point:NLAPolynomialDegree.readComplex a.memory (a.indices 113707) tgt.val=z
  coeff:∀ i:Fin r,NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+4)) (i.val*n+tgt.val)=c i
  center:cellCenterAt a=cellCenter (cellWidth h) I
  width:a.registers 190414=cellWidth h

theorem ActiveCandidateData.copy {n k r T h s K B:ℕ}{side:Bool}{x:Fin k→ℂ}{c:Fin r→ℂ}{z:ℂ}{tgt:Fin n}{I:GridKey}{a f:MachineState}
    (old:ActiveCandidateData side x c z tgt I T h s K B a)
    (ix:∀ q,targetColumnIKept q → f.indices q=a.indices q) (regs:∀ q,maskReKept q → f.registers q=a.registers q)
    (pre:∀ y,y<B → f.memory y=a.memory y):ActiveCandidateData side x c z tgt I T h s K B f:=by
  have rk:=ix (savedLowRank side) (by cases side <;> decide)
  have target:=ix 113707 (by decide)
  have co:=ix (savedLowRank side+4) (by cases side <;> decide)
  have flag:=ix 191409 (by decide)
  have same:cellCenterAt f=cellCenterAt a:=by
    apply Complex.ext <;> first | exact regs 190412 (by decide) | exact regs 190413 (by decide)
  refine ⟨(ix _ (by decide)).trans old.dest,(ix _ (by decide)).trans old.common,(ix _ (by decide)).trans old.length,rk.trans old.rank,
    (ix _ (by decide)).trans old.zero,flag.symm ▸ old.bin,flag.symm ▸ old.enabled,(ix _ (by decide)).trans old.target,(ix _ (by decide)).trans old.dimension,
    target.symm ▸ old.pointRoom,co.symm ▸ old.coefficientRoom,?_,?_,same.trans old.center,(regs _ (by decide)).trans old.width⟩
  · rw [target,←old.point]
    apply read_complex_words <;> apply pre <;> have:=tgt.isLt <;> have:=old.pointRoom <;> omega
  · intro i;rw [co,←old.coeff i]
    have fit:=Nat.mul_le_mul_right n i.isLt
    change (i.val+1)*n≤r*n at fit
    rw [Nat.add_mul,Nat.one_mul] at fit
    apply read_complex_words <;> apply pre <;> have:=tgt.isLt <;> have:=old.coefficientRoom <;> omega
end NLARootBatch.MomentGeometry
end
