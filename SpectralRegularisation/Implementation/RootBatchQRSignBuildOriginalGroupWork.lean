module

public import SpectralRegularisation.Implementation.RootBatchQRSignPackOriginalMatrixWork
public import SpectralRegularisation.Implementation.RootBatchQRSignReadOriginalGroupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def signBuildOriginalGroup (side : Bool):=sequenceProgram (signReadOriginalGroup side) (signPackOriginalMatrix side)
def signOriginalGroupPrice (n m b : ℕ):ℕ:=m*(28*n+64+11*Nat.clog 2 (n+1))+12*b+signPackAndPlacePrice n m b+57

theorem build_original_sign_group (a : MachineState) (pc : a.pc=0) (side : Bool) (n m b : ℕ) (lab : ℕ→ℕ)
    (dim : a.indices 179000=n) (total : a.indices 179001=m) (npos : 0<n) (bit : a.indices 178103=b) (budget : (2*n)^4≤2^b)
    (labels : ∀ i<m,a.memory (signLabelAddr a i)=(lab i:ℝ)) (stored : ∀ i<m,signLabelAddr a i<a.indices 31)
    (source : a.indices (signOriginalMatrixPort side)+2*(n*n)≤a.indices 31) (bounds : ∀ i<m,lab i<n)
    (size : ∀ i<m,∀ j<n,‖signOriginalEntry a side n (lab i) j‖≤signMatrixScale b side) :
    ∃ t f,execute (signBuildOriginalGroup side) t a=some f ∧ Halted (signBuildOriginalGroup side) f ∧ t≤signOriginalGroupPrice n m b ∧
      SignedCoordinateTable f side n m b (fun i j=>signOriginalEntry a side n (lab i) j) ∧
      f.indices 31=a.indices 31+2*n+2*(m*n)+2*(m*n+m+n) ∧ f.indices 179009=f.indices 31 ∧
      ∀ x,x<a.indices 31 → f.memory x=a.memory x:=by
  obtain ⟨u,g,go,hg,ct,_,nh,mh,ptr,top,bits,words,fr⟩:=sign_read_original_group a pc side n m lab dim total npos labels stored source bounds
  let c:={g with pc:=0}
  have span : c.indices 179031+2*(m*n)≤c.indices 31:=top.ge
  obtain ⟨v,f,run,hh,vt,built,front,out,old⟩:=sign_pack_original_matrix c rfl n m b side (fun i j=>signOriginalEntry a side n (lab i) j)
    npos budget nh mh (bits.trans bit) span size words
  have fc : c.indices 31=a.indices 31+2*n+2*(m*n):=by change g.indices 31=_;rw [top,ptr]
  rw [fc] at front
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg run,halted_sequence _ _ _ hh,by unfold signOriginalGroupPrice;omega,
    ⟨built.dim,built.size,built.bits,built.shift,built.radix,built.place,built.mesh,built.budget,built.amplitude,built.cols,built.biases,built.resident⟩,front,out,?_⟩
  intro x hx;exact (old x (by change x<g.indices 179031;omega)).trans (fr x hx)
end NLARootBatch.Packed
end
