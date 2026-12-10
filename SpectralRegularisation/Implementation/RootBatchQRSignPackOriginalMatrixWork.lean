module

public import SpectralRegularisation.Implementation.RootBatchQRSignScalePackPlaceWork
public import SpectralRegularisation.Implementation.RootBatchQRSignConstantsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def signPackOriginalMatrix (side : Bool):=sequenceProgram (signSetConstants side) signScalePackAndPlace

theorem sign_pack_original_matrix (a : MachineState) (pc : a.pc=0) (n m b : ℕ) (side : Bool) (z : ℕ→ℕ→ℂ)
    (n1 : 1≤n) (budget : (2*n)^4≤2^b) (nh : a.indices 179000=n) (mh : a.indices 179001=m) (bit : a.indices 178103=b)
    (span : a.indices 179031+2*(m*n)≤a.indices 31) (size : ∀ i<m,∀ j<n,‖z i j‖≤signMatrixScale b side)
    (input : ∀ i<m,∀ j<n,NLAPolynomialDegree.readComplex a.memory (a.indices 179031) (i*n+j)=z i j) :
    ∃ t f,execute (signPackOriginalMatrix side) t a=some f ∧ Halted (signPackOriginalMatrix side) f ∧
      t≤12*b+47+signPackAndPlacePrice n m b ∧ SignedCoordinateTable f side n m b z ∧ f.indices 31=a.indices 31+2*(m*n+m+n) ∧
      f.indices 179009=f.indices 31 ∧ ∀ x,x<a.indices 179031 → f.memory x=a.memory x:=by
  obtain ⟨g,go,hg,kb,mesh,shift,radix,sc,mem,fc,ix⟩:=sign_constants a pc side b bit
  let c:={g with pc:=0}
  have ptr : c.indices 179031=a.indices 179031:=ix _ (by decide) (by decide)
  have cap : c.indices 31=a.indices 31:=fc
  have cm : c.memory=a.memory:=mem
  obtain ⟨v,f,run,hh,ct,built,front,out,fr⟩:=sign_scale_pack_and_place c rfl n m b side z n1 budget
    ((ix _ (by decide) (by decide)).trans nh) ((ix _ (by decide) (by decide)).trans mh) sc kb mesh shift radix
    (by rwa [ptr,cap]) size (by intro i hi j hj;rw [ptr,cm];exact input i hi j hj)
  rw [cap] at front
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg run,halted_sequence _ _ _ hh,by omega,
    ⟨built.dim,built.size,built.bits,built.shift,built.radix,built.place,built.mesh,built.budget,built.amplitude,built.cols,built.biases,built.resident⟩,front,out,?_⟩
  intro x hx;exact (fr x (by rwa [ptr])).trans (congrFun cm x)
end NLARootBatch.Packed
end
