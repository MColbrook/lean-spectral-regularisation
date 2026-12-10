module

public import SpectralRegularisation.Implementation.RootBatchQRSignScatterScanWork
public import SpectralRegularisation.Implementation.RootBatchQRReferenceSignGroupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def signGroupIntoOriginal:=sequenceProgram referenceSignGroup signScatterScan

theorem sign_group_into_original {n m b : ℕ} (a : MachineState) (pc : a.pc=0) (side : Bool)
    (sig : MachineState) (raw nom : Bool→ℕ) (sg : SignBank n sig raw nom)
    (z : ℕ→ℕ→ℂ) (tab : SignedCoordinateTable a side n m b z)
    (signs : ∀ j<n,a.memory (a.indices 179007+j)=sig.memory (raw side+j)) (scaled : a.memory (a.indices 179008)=sig.memory (nom side))
    (rawLive : a.indices 179007+n≤a.indices 179009) (nomLive : a.indices 179008<a.indices 179009)
    (lab : ℕ→ℕ) (valid : SignScatterInput a lab n m) (start : a.indices 179011=0) (unit : a.indices 179014=1) :
    ∃ t f,execute signGroupIntoOriginal t a=some f ∧ Halted signGroupIntoOriginal f ∧
      t≤2*(11*n+m*(7*(26*b)+27)+29)+m*(30+11*Nat.clog 2 (n+1))+4 ∧
      (∀ i<m,∀ p : Bool,f.memory (signPairAddr a lab i+(if p then 1 else 0))=
        ∑ j∈Finset.range n,signMatrixWord b side (complexPlane p (z i j))*sig.memory (nom side+j)) ∧
      (∀ x,(∀ j<m,x≠signPairAddr a lab j ∧ x≠signPairAddr a lab j+1) →
        (x<a.indices 179009 ∨ a.indices 179009+2*m≤x) → f.memory x=a.memory x) ∧
      f.indices 31=a.indices 31 ∧ f.indices 179011=m:=by
  obtain ⟨u,g,go,hg,cost,vals,frame,front,inds,regs⟩:=reference_sign_group a pc side sig raw nom sg z tab signs scaled rawLive nomLive
  let c:={g with pc:=0}
  have key (k : ℕ) (lo : 179000≤k) (ne : k≠179019) : c.indices k=a.indices k:=inds k lo ne
  have la (i : ℕ) : signLabelAddr c i=signLabelAddr a i:=by unfold signLabelAddr;rw [key _ (by decide) (by decide),key _ (by decide) (by decide)]
  have dst : c.indices 179013=a.indices 179013:=key _ (by decide) (by decide)
  have src : c.indices 179009=a.indices 179009:=key _ (by decide) (by decide)
  have cp (i : ℕ) : signPairAddr c lab i=signPairAddr a lab i:=by unfold signPairAddr;rw [dst]
  have next : SignScatterInput c lab n m:=by
    refine ⟨?_,?_,valid.bounds,valid.distinct,?_⟩
    · intro i hi;rw [la];have l:=valid.labelLow i hi;have room:=valid.planar
      change g.memory _=_;rw [frame _ (Or.inl (by omega))];exact valid.labels i hi
    · intro i hi;rw [la,dst];exact valid.labelLow i hi
    · rw [dst,src];exact valid.planar
  obtain ⟨v,f,run,hh,vt,endIndex,out⟩:=scatter_signed_coordinates c rfl lab next ((key _ (by decide) (by decide)).trans start)
    ((key _ (by decide) (by decide)).trans tab.size) ((key _ (by decide) (by decide)).trans unit)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg run,halted_sequence _ _ _ hh,by omega,?_,?_,?_,endIndex⟩
  · intro i hi p;cases p
    · have r:=out.realRows i hi;rw [cp,src] at r
      change f.memory (signPairAddr a lab i+0)=_;rw [Nat.add_zero,r];exact vals false i hi
    · have w:=out.imagRows i hi;rw [cp,src] at w
      change f.memory (signPairAddr a lab i+1)=_;rw [w]
      have q:=vals true i hi;simpa [signGroupOut,tab.size,Nat.add_right_comm] using q
  · intro x outside scratch
    have fr:=out.frame x (fun i hi=>by rw [cp];exact outside i hi)
    exact fr.trans (frame x scratch)
  · exact (out.indices _ (by decide) (by decide) (by decide)).trans front
end NLARootBatch.Packed
end
