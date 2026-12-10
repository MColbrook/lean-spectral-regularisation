module

public import SpectralRegularisation.Implementation.RootBatchQRSignReadOriginalGroupWork
public import SpectralRegularisation.Implementation.RootBatchQRSignScaleIndexedCacheWork
public import SpectralRegularisation.Implementation.RootBatchQRSignConstantsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 15000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def signBuildCache (side : Bool):=sequenceProgram (signReadOriginalGroup side) (sequenceProgram (signSetConstants side) signScaleCache)
def signBuildCachePrice (n m b : ℕ):ℕ:=m*(28*n+64+11*Nat.clog 2 (n+1))+12*b+18*(m*n)+2*(m*n*(7*(26*b)+26)+4*m+n*(15*m+12)+34)+76

theorem build_indexed_cache_from_original (a : MachineState) (pc : a.pc=0) (side : Bool) (n m b : ℕ) (lab : ℕ→ℕ)
    (dim : a.indices 179000=n) (total : a.indices 179001=m) (npos : 0<n) (bit : a.indices 178103=b) (budget : (2*n)^4≤2^b)
    (labels : ∀ i<m,a.memory (signLabelAddr a i)=(lab i:ℝ)) (stored : ∀ i<m,signLabelAddr a i<a.indices 31)
    (source : a.indices (signOriginalMatrixPort side)+2*(n*n)≤a.indices 31) (bounds : ∀ i<m,lab i<n)
    (size : ∀ i<m,∀ j<n,‖signOriginalEntry a side n (lab i) j‖≤signMatrixScale b side) :
    ∃ t f,execute (signBuildCache side) t a=some f ∧ Halted (signBuildCache side) f ∧ t≤signBuildCachePrice n m b ∧
      SignCacheData f.memory (a.indices 31) n m b side (fun i j=>signOriginalEntry a side n (lab i) j) ∧
      f.indices 31=signCacheTop (a.indices 31) n m ∧ ∀ x,x<a.indices 31 → f.memory x=a.memory x:=by
  obtain ⟨u,g,go,hg,ct,_,nh,mh,ptr,top,bits,words,fr⟩:=sign_read_original_group a pc side n m lab dim total npos labels stored source bounds
  let c:={g with pc:=0}
  obtain ⟨h,ex,hh,kb,mesh,shift,radix,sc,mem,fc,ix⟩:=sign_constants c rfl side b (bits.trans bit)
  let d:={h with pc:=0}
  have p : d.indices 179031=c.indices 179031:=ix _ (by decide) (by decide)
  have base : d.indices 179031=a.indices 31+2*n:=p.trans ptr
  have cap : d.indices 31=a.indices 31+2*n+2*(m*n):=by change h.indices 31=_;rw [fc];change g.indices 31=_;rw [top,ptr]
  have dm : d.memory=c.memory:=mem
  obtain ⟨v,f,run,halt,vt,data,last,old⟩:=scale_to_indexed_sign_cache d rfl (a.indices 31) n m b side
    (fun i j=>signOriginalEntry a side n (lab i) j) npos budget ((ix _ (by decide) (by decide)).trans nh)
    ((ix _ (by decide) (by decide)).trans mh) sc kb mesh shift radix base cap size
    (by intro i hi j hj;rw [p,dm];exact words i hi j hj)
  have all:=execute_sequence _ _ _ _ _ _ _ go hg (execute_sequence _ _ _ _ _ _ _ ex hh run)
  refine ⟨_,_,all,halted_sequence _ _ _ (halted_sequence _ _ _ halt),by unfold signBuildCachePrice;omega,
    ⟨data.data⟩,last,?_⟩
  intro x hx;exact (old x hx).trans ((congrFun dm x).trans (fr x hx))
end NLARootBatch.Packed
end
