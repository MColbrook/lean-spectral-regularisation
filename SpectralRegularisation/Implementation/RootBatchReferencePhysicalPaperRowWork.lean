module

public import SpectralRegularisation.Implementation.RootAssemblyQStoredTailWork
public import SpectralRegularisation.Implementation.RootAssemblyQRPrefixCertificateWork
public import SpectralRegularisation.Implementation.RootBatchPaperRowFromPrefixWork
public import SpectralRegularisation.Implementation.RootBatchOccupiedPrecisionGroupsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.FinalQ NLARootMixedQR NLARootBatch.OccupiedGroups

def physicalPaperRow {n:ℕ} (level:Fin n→ℕ) (b:ℕ) (gs:ℕ→SelectedGroup) (fields:ℕ→ℕ→ℕ) (q:ℕ→ℕ)
    (basis:Bool→ℕ→ℕ→ℝ) (y:Fin n→ℂ) (x:Fin n→EuclideanSpace ℂ (Fin n)) (R:CMatrix n) : PaperRow n :=
  ⟨groupCount level,b,gs,fields,q,basis,fun i=>2^level i,y,x,R⟩

theorem paper_row_of_physical_factors {n b limit:ℕ} (level:Fin n→ℕ) (a:MachineState) (left:Bool)
    (gs:ℕ→SelectedGroup) (fields:ℕ→ℕ→ℕ) (q:ℕ→ℕ) (basis:Bool→ℕ→ℕ→ℝ)
    (y:Fin n→ℂ) (x:Fin n→EuclideanSpace ℂ (Fin n)) (Q R:CMatrix n)
    (factors:QRPrefix le_rfl x (fun i=>2^level i) Q R) (matrix:finalBasisMatrix n basis=Q)
    (coeff:∀ i,‖y i‖≤2*groupScale (2^level i)) (normed:‖∑ i,y i • x i‖≤2)
    (budget:∀ i,(2*n)^4≤2^(2^level i)) (count:a.indices 133002=groupCount level)
    (high:∀ g:Fin (groupCount level),(gs g.val).size=groupSize level g)
    (frozen:FrozenTargetGroups (allocatedTarget a) n (groupCount level) left gs fields)
    (partition:Nonempty (GroupPartition (allocatedTarget a) left n (groupCount level) gs fields R y))
    (last:(allocatedTarget a).indices 133001+21*groupCount level+21≤a.indices 31)
    (endFits:limit≤a.indices 31) (anchor:(allocatedTarget a).indices 132797=a.indices 31)
    (tail:FinalQRecord n b ((allocatedTarget a).indices 133001+21*groupCount level) limit (allocatedTarget a).memory q basis)
    (out:directionSlot (allocatedTarget a) left+2*n≤a.indices 31) :
    let row:=physicalPaperRow level b gs fields q basis y x R
    row.Inputs a left ∧ row.ReadSpans a left (a.indices 31) :=by
  intro row
  have room:=frozen.room
  have fit:limit≤(allocatedTarget a).indices 133011:=by omega
  obtain ⟨table,col,bias⟩:=pending_of_record (allocatedTarget a) (groupCount level) n b limit q basis tail fit
  have cs(p): (storedScene (groupAt (allocatedTarget a) (groupCount level)) q).indices (columnPort p)+n≤a.indices 31:=(col p).trans endFits
  have bs(p): (storedScene (groupAt (allocatedTarget a) (groupCount level)) q).indices (biasPort p)+n≤a.indices 31:=(bias p).trans endFits
  refine ⟨⟨count,frozen,last,tail.words,table,cs,bs,partition,?_,budget,coeff,?_,normed,?_,out⟩,?_⟩
  · intro g;exact (group_size_positive level g).trans_eq (high g).symm
  · intro i
    change ‖mixedQRColumn basis R i-x i‖≤1/(groupScale (2^level i))^8
    have h:=factors.reconstruction i
    change ‖rebuiltColumn Q R i-x i‖≤(columnAccuracy (2^level i))^8 at h
    simpa only [mixedQRColumn,matrix,rebuiltColumn,columnAccuracy,groupScale,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow] using h
  · intro i j h
    change ‖((finalBasisMatrix n basis)ᴴ*(finalBasisMatrix n basis)-1) i j‖≤1/(groupScale (2^level j))^2
    have t:=factors.gram i j h
    change ‖(Qᴴ*Q-1) i j‖≤(columnAccuracy (2^level j))^2 at t
    simpa only [matrix,columnAccuracy,groupScale,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow] using t
  · refine ⟨?_,?_,cs,bs⟩
    · intro j hj;change j≤groupCount level at hj
      change (allocatedTarget a).indices 133001+21*j+21≤a.indices 31;omega
    · intro j hj;exact anchor ▸ frozen.bounds j hj
end NLARootBatch.ReferenceTransport
end
