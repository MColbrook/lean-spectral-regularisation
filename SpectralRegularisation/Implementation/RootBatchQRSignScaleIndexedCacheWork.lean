module

public import SpectralRegularisation.Implementation.RootBatchQRSignCachedPackAddressesWork
public import SpectralRegularisation.Implementation.RootBatchQRSignIndexedTablePortsWork
public import SpectralRegularisation.Implementation.RootBatchQRSignScaleRawMatrixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def signScaleCache:=sequenceProgram signScaleRawMatrix buildBothPlanes

theorem scale_to_indexed_sign_cache (a : MachineState) (pc : a.pc=0) (base n m b : ℕ) (side : Bool) (z : ℕ→ℕ→ℂ)
    (hn : 1≤n) (budget : (2*n)^4≤2^b) (nh : a.indices 179000=n) (mh : a.indices 179001=m)
    (sc : a.registers 179030=signMatrixScale b side) (bits : a.indices 132702=26*b) (mesh : a.registers 132730=groupMesh b)
    (shift : a.registers 132731=(groupMantissa b:ℝ)) (radix : a.registers 132732=((2^(26*b):ℕ):ℝ))
    (ptr : a.indices 179031=base+2*n) (cap : a.indices 31=base+2*n+2*(m*n))
    (size : ∀ i<m,∀ j<n,‖z i j‖≤signMatrixScale b side)
    (input : ∀ i<m,∀ j<n,NLAPolynomialDegree.readComplex a.memory (a.indices 179031) (i*n+j)=z i j) :
    ∃ t f,execute signScaleCache t a=some f ∧ Halted signScaleCache f ∧
      t≤18*(m*n)+2*(m*n*(7*(26*b)+26)+4*m+n*(15*m+12)+34)+19 ∧
      SignCacheData f.memory base n m b side z ∧ f.indices 31=signCacheTop base n m ∧
      ∀ x,x<base → f.memory x=a.memory x:=by
  obtain ⟨g,go,hg,ht,wd,pointer,front,words,old,kb,reg⟩:=sign_scale_raw_matrix a pc side n m b z nh mh sc input
  let c:={g with pc:=0}
  have top : c.indices 31=base+2*n+2*(m*n):=front.trans cap
  have live : c.indices 132854+2*(m*n)≤c.indices 31:=by change g.indices 132854+_≤_;rw [pointer,ptr,top]
  obtain ⟨v,f,ex,hh,ct,fc,data,_,keep,bias,cols⟩:=pack_cached_sign_coordinates c rfl n m b side z hn budget ht wd (kb.trans bits)
    ((reg _ (by decide)).trans shift) ((reg _ (by decide)).trans radix) ((reg _ (by decide)).trans mesh) live words size
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg ex,halted_sequence _ _ _ hh,by omega,⟨?_⟩,?_,?_⟩
  · intro p;change Resident _ _ _ _ _ _ _ f.memory
    have B : f.indices (planeBias p)=signCacheBias base n m p:=by rw [bias,top];rfl
    have C : f.indices (planeColumn p)=signCacheColumns base n m p:=by rw [cols,top];rfl
    simpa only [B,C] using data p
  · change f.indices 31=signCacheTop base n m;rw [fc,top];rfl
  · intro x hx;exact (keep x (by omega)).trans (old x (Or.inl (by omega)))
end NLARootBatch.Packed
end
