module

public import SpectralRegularisation.Implementation.RootBatchQRSignIndexedTablePortsWork
public import SpectralRegularisation.Implementation.RootBatchQRSignConstantsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 15000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

def signReopenGroup (side : Bool):=sequenceProgram (signSetConstants side) (sequenceProgram (program signCachePorts) signPlaceAndPublish)

theorem reopen_indexed_sign_cache (a : MachineState) (pc : a.pc=0) (side : Bool) (n m b : ℕ) (z : ℕ→ℕ→ℂ)
    (dim : a.indices 179000=n) (width : a.indices 179001=m) (bd : a.indices 178103=b)
    (budget : (2*n)^4≤2^b) (size : ∀ i<m,∀ j<n,‖z i j‖≤signMatrixScale b side)
    (live : signCacheTop (cacheRunBase a) n m≤a.indices 31)
    (cache : SignCacheData a.memory (cacheRunBase a) n m b side z) :
    ∃ f,execute (signReopenGroup side) (12*b+3*m+94) a=some f ∧ Halted (signReopenGroup side) f ∧
      SignedCoordinateTable f side n m b z ∧ f.memory=a.memory ∧ f.indices 31=a.indices 31 ∧ f.indices 179009=a.indices 31:=by
  obtain ⟨g,go,hg,kb,mesh,shift,radix,sc,mem,front,ix⟩:=sign_constants a pc side b bd
  let c:={g with pc:=0}
  have colN : c.indices 179000=n:=(ix _ (by decide) (by decide)).trans dim
  have rowM : c.indices 179001=m:=(ix _ (by decide) (by decide)).trans width
  have original : cacheRunBase c=cacheRunBase a:=by
    unfold cacheRunBase;simp only [show c.indices 179050=a.indices 179050 from ix _ (by decide) (by decide),show c.indices 179000=a.indices 179000 from ix _ (by decide) (by decide),
      show c.indices 179051=a.indices 179051 from ix _ (by decide) (by decide),show c.indices 179010=a.indices 179010 from ix _ (by decide) (by decide)]
  obtain ⟨route,hr,cols,bias,ht,wd,bits,top,mem',reg⟩:=sign_cache_ports c rfl
  let d:={run signCachePorts c with pc:=0}
  have cm : d.memory=a.memory:=mem'.trans mem
  have cap : d.indices 31=a.indices 31:=top.trans front
  have cp (p : Bool) : d.indices (planeColumn p)=signCacheColumns (cacheRunBase a) n m p:=by simpa only [original,colN,rowM] using cols p
  have bp (p : Bool) : d.indices (planeBias p)=signCacheBias (cacheRunBase a) n m p:=by simpa only [original,colN,rowM] using bias p
  have reg' (k : ℕ) : d.registers k=g.registers k:=congrFun reg k
  obtain ⟨f,ex,hh,built,keep,ptr,fc⟩:=place_sign_table d rfl side n m b z (ht.trans rowM) (wd.trans colN) (bits.trans kb)
    ((reg' _).trans shift) ((reg' _).trans radix) ((reg' _).trans mesh) ((reg' _).trans sc) budget size
    (by intro p;rw [cm,cp,bp];exact cache.data p)
    (by intro p;rw [cap,cp,bp];obtain ⟨_,h,_,q⟩:=sign_cache_location_bounds (cacheRunBase a) n m p;exact ⟨q.trans live,h.trans live⟩)
  have whole:=execute_sequence _ _ _ _ _ _ _ go hg (execute_sequence _ _ _ _ _ _ _ route hr ex)
  rw [show 12*b+46+1+(22+1+(3*m+24))=12*b+3*m+94 by omega] at whole
  exact ⟨_,whole,halted_sequence _ _ _ (halted_sequence _ _ _ hh),⟨built.dim,built.size,built.bits,built.shift,built.radix,built.place,built.mesh,built.budget,built.amplitude,built.cols,built.biases,built.resident⟩,keep.trans cm,fc.trans cap,ptr.trans cap⟩
end NLARootBatch.Packed
end
