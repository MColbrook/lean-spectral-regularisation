module

public import SpectralRegularisation.Implementation.RootBatchQRSignReopenInputPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

theorem restart_table {a : MachineState} {b n m : ℕ} {side : Bool} {z : ℕ→ℕ→ℂ} (h : SignedCoordinateTable a side n m b z) :
    SignedCoordinateTable (signScatterReady a) side n m b z:=by
  refine ⟨?_,?_,?_,h.shift,h.radix,h.place,h.mesh,h.budget,h.amplitude,?_,?_,?_⟩
  · simpa [signScatterReady] using h.dim
  · simpa [signScatterReady] using h.size
  · simpa [signScatterReady] using h.bits
  · intro p;have prev:=h.cols p;cases p <;> simpa [signScatterReady,signGroupCols] using prev
  · intro p;have prev:=h.biases p;cases p <;> simpa [signScatterReady,signGroupBias] using prev
  · intro p;have prev:=h.resident p;cases p <;> simpa [signScatterReady,signGroupCols,signGroupBias] using prev

def signUseCacheGroup (side : Bool):=sequenceProgram (signReopenGroup side) (sequenceProgram signRestartScatter signGroupIntoOriginal)

theorem use_cached_signed_group {n m b : ℕ} (a : MachineState) (pc : a.pc=0) (side : Bool)
    (sig : MachineState) (raw nom : Bool→ℕ) (sg : SignBank n sig raw nom) (z : ℕ→ℕ→ℂ)
    (dim : a.indices 179000=n) (width : a.indices 179001=m) (bd : a.indices 178103=b)
    (budget : (2*n)^4≤2^b) (size : ∀ i<m,∀ j<n,‖z i j‖≤signMatrixScale b side)
    (live : signCacheTop (cacheRunBase a) n m≤a.indices 31) (cache : SignCacheData a.memory (cacheRunBase a) n m b side z)
    (signs : ∀ j<n,a.memory (a.indices 179007+j)=sig.memory (raw side+j)) (scaled : a.memory (a.indices 179008)=sig.memory (nom side))
    (rawLive : a.indices 179007+n≤a.indices 31) (nomLive : a.indices 179008<a.indices 31)
    (lab : ℕ→ℕ) (words : ∀ i<m,a.memory (signLabelAddr a i)=(lab i:ℝ)) (labelLow : ∀ i<m,signLabelAddr a i<a.indices 179013)
    (bounds : ∀ i<m,lab i<n) (distinct : ∀ i<m,∀ j<m,i≠j → lab i≠lab j) (destLive : a.indices 179013+2*n≤a.indices 31) :
    ∃ t f,execute (signUseCacheGroup side) t a=some f ∧ Halted (signUseCacheGroup side) f ∧
      t≤12*b+3*m+2*(11*n+m*(7*(26*b)+27)+29)+m*(30+11*Nat.clog 2 (n+1))+102 ∧
      (∀ i<m,∀ p : Bool,f.memory (signPairAddr a lab i+(if p then 1 else 0))=∑ j∈Finset.range n,signMatrixWord b side (complexPlane p (z i j))*sig.memory (nom side+j)) ∧
      (∀ x,(∀ j<m,x≠signPairAddr a lab j ∧ x≠signPairAddr a lab j+1) → (x<a.indices 31 ∨ a.indices 31+2*m≤x) → f.memory x=a.memory x) ∧
      f.indices 31=a.indices 31:=by
  obtain ⟨g,go,hg,tab,mem,front,offset⟩:=reopen_indexed_sign_cache a pc side n m b z dim width bd budget size live cache
  obtain ⟨rawp,nomp,start,records,dest⟩:=reopen_query_inputs side go
  let c:={g with pc:=0}
  obtain ⟨ex,hh⟩:=restart_scatter c rfl
  let d:={signScatterReady c with pc:=0}
  have idx (k : ℕ) (ne : k≠179011) (q : k≠179014) : d.indices k=g.indices k:=by simp [d,c,signScatterReady,Function.update_of_ne ne,Function.update_of_ne q]
  have tabc : SignedCoordinateTable c side n m b z:=⟨tab.dim,tab.size,tab.bits,tab.shift,tab.radix,tab.place,tab.mesh,tab.budget,tab.amplitude,tab.cols,tab.biases,tab.resident⟩
  have tr:=restart_table tabc
  have tabd : SignedCoordinateTable d side n m b z:=⟨tr.dim,tr.size,tr.bits,tr.shift,tr.radix,tr.place,tr.mesh,tr.budget,tr.amplitude,tr.cols,tr.biases,tr.resident⟩
  have dm : d.memory=a.memory:=mem
  have raw' : d.indices 179007=a.indices 179007:=(idx _ (by decide) (by decide)).trans rawp
  have nom' : d.indices 179008=a.indices 179008:=(idx _ (by decide) (by decide)).trans nomp
  have out : d.indices 179009=a.indices 31:=(idx _ (by decide) (by decide)).trans offset
  have dst : d.indices 179013=a.indices 179013:=(idx _ (by decide) (by decide)).trans dest
  have indices (i : ℕ) : signLabelAddr d i=signLabelAddr a i:=by unfold signLabelAddr;rw [(idx 179012 (by decide) (by decide)).trans records,(idx 179010 (by decide) (by decide)).trans start]
  have pa (i : ℕ) : signPairAddr d lab i=signPairAddr a lab i:=by unfold signPairAddr;rw [dst]
  have inp : SignScatterInput d lab n m:=by
    refine ⟨?_,?_,bounds,distinct,?_⟩
    · intro i hi;rw [indices,dm];exact words i hi
    · intro i hi;rw [indices,dst];exact labelLow i hi
    · rw [dst,out];exact destLive
  obtain ⟨t,f,run,hr,cost,w,fr,cap,_⟩:=sign_group_into_original d rfl side sig raw nom sg z tabd
    (by intro j hj;rw [raw',dm];exact signs j hj) (by rwa [nom',dm]) (by rwa [raw',out]) (by rwa [nom',out])
    lab inp (by simp [d,signScatterReady]) (by simp [d,signScatterReady])
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg (execute_sequence _ _ _ _ _ _ _ ex hh run),halted_sequence _ _ _ (halted_sequence _ _ _ hr),
    by omega,?_,?_,cap.trans ((idx _ (by decide) (by decide)).trans front)⟩
  · intro i hi p;simpa only [pa,relocateState] using w i hi p
  · intro x no outside;apply Eq.trans (fr x _ _) (congrFun dm x)
    · intro j hj;rw [pa];exact no j hj
    · rwa [out]
end NLARootBatch.Packed
end
