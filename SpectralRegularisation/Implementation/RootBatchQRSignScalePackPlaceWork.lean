module

public import SpectralRegularisation.Implementation.RootBatchQRSignScaleRawMatrixWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPlacePublishWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPackedPortFramesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def signScalePackAndPlace:=sequenceProgram signScaleRawMatrix (sequenceProgram buildBothPlanes signPlaceAndPublish)
def signPackAndPlacePrice (n m b : ℕ):ℕ:=18*(m*n)+2*(m*n*(7*(26*b)+26)+4*m+n*(15*m+12)+34)+3*m+44

theorem sign_scale_pack_and_place (a : MachineState) (pc : a.pc=0) (n m b : ℕ) (side : Bool) (z : ℕ→ℕ→ℂ)
    (n1 : 1≤n) (budget : (2*n)^4≤2^b) (nh : a.indices 179000=n) (mh : a.indices 179001=m)
    (sc : a.registers 179030=signMatrixScale b side) (bits : a.indices 132702=26*b) (mesh : a.registers 132730=groupMesh b)
    (shift : a.registers 132731=(groupMantissa b:ℝ)) (radix : a.registers 132732=((2^(26*b):ℕ):ℝ))
    (span : a.indices 179031+2*(m*n)≤a.indices 31) (size : ∀ i<m,∀ j<n,‖z i j‖≤signMatrixScale b side)
    (input : ∀ i<m,∀ j<n,NLAPolynomialDegree.readComplex a.memory (a.indices 179031) (i*n+j)=z i j) :
    ∃ t f,execute signScalePackAndPlace t a=some f ∧ Halted signScalePackAndPlace f ∧ t≤signPackAndPlacePrice n m b ∧
      SignedCoordinateTable f side n m b z ∧ f.indices 31=a.indices 31+2*(m*n+m+n) ∧ f.indices 179009=f.indices 31 ∧
      ∀ x,x<a.indices 179031 → f.memory x=a.memory x:=by
  obtain ⟨g,ex,hg,ht,wd,ptr,cap,w,old,kb,reg⟩:=sign_scale_raw_matrix a pc side n m b z nh mh sc input
  let c:={g with pc:=0}
  have top : c.indices 132854+2*(m*n)≤c.indices 31:=by change g.indices 132854+_≤g.indices 31;rw [ptr,cap];exact span
  obtain ⟨v,h,go,hh,cost,front,packed,live,keep⟩:=pack_sign_coordinates c rfl n m b side z n1 budget ht wd (kb.trans bits)
    ((reg _ (by decide)).trans shift) ((reg _ (by decide)).trans radix) ((reg _ (by decide)).trans mesh) top w size
  obtain ⟨rows,cols,precision,rg⟩:=sign_pack_preserves_inputs go
  let d:={h with pc:=0}
  obtain ⟨f,pub,hp,built,mem,out,fc⟩:=place_sign_table d rfl side n m b z (rows.trans ht) (cols.trans wd) (precision.trans (kb.trans bits))
    ((rg _ (by decide)).trans ((reg _ (by decide)).trans shift)) ((rg _ (by decide)).trans ((reg _ (by decide)).trans radix))
    ((rg _ (by decide)).trans ((reg _ (by decide)).trans mesh)) ((rg _ (by decide)).trans ((reg _ (by decide)).trans sc)) budget size packed live
  have whole:=execute_sequence _ _ _ _ _ _ _ ex hg (execute_sequence _ _ _ _ _ _ _ go hh pub)
  have high : h.indices 31=a.indices 31+2*(m*n+m+n):=by change h.indices 31=g.indices 31+_ at front;rw [front,cap]
  refine ⟨_,_,whole,halted_sequence _ _ _ (halted_sequence _ _ _ hp),by unfold signPackAndPlacePrice;omega,
    ⟨built.dim,built.size,built.bits,built.shift,built.radix,built.place,built.mesh,built.budget,built.amplitude,built.cols,built.biases,built.resident⟩,fc.trans high,out.trans fc.symm,?_⟩
  intro x hx;exact (congrFun mem x).trans ((keep x (by change x<g.indices 31;omega)).trans (old x (Or.inl hx)))
end NLARootBatch.Packed
end
