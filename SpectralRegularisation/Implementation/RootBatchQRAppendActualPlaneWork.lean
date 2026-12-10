module

public import SpectralRegularisation.Implementation.RootBatchQRAppendPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient
def qrNextReal (adj : Bool) (A : ℕ→ℕ→ℝ) (i j : ℕ):ℝ:=if adj then A j i else A i j
def qrEntryInt (b : ℕ) (mat : Bool→ℕ→ℕ→ℝ) (imag : Bool) (i j : ℕ) : ℤ:=meshInt (mat imag i j) (groupMesh (8*b))
structure QRAppendOneSource (a : MachineState) (adj imag : Bool) (N j b : ℕ) (mat : Bool→ℕ→ℕ→ℝ) : Prop where
  dim : a.indices 178100=N
  rank : a.indices 178101=j
  positive : 1≤N
  budget : (2*N)^4≤2^b
  bits : a.indices 178102=26*(8*b)
  mesh : a.registers 178100=groupMesh (8*b)
  shift : a.registers 178101=(groupMantissa (8*b):ℝ)
  radix : a.registers 178102=((2^(26*(8*b)):ℕ):ℝ)
  stored : planeResident adj (26*(8*b)) N j (groupMantissa (8*b):ℤ) (qrEntryInt b mat imag)
    (a.indices (qrExtra adj imag)) (a.indices (qrActive adj imag)) a.memory
theorem QRTableSource.one_plane {a : MachineState} {adj : Bool} {N j b : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (h : QRTableSource a adj N j b mat) (imag : Bool) : QRAppendOneSource a adj imag N j b mat:=by
  refine ⟨h.dim,h.rank,h.positive,h.budget,h.bits,h.mesh,h.shift,h.radix,?_⟩
  cases adj <;> exact h.stored imag
def qrAppendPlane (adj imag : Bool):=sequenceProgram (qrAppendSetup adj imag) (quantizedExtension adj)
theorem qr_append_actual_plane {N j b : ℕ} (a : MachineState) (pc : a.pc=0) (adj imag : Bool) (mat : Bool→ℕ→ℕ→ℝ)
    (src : QRAppendOneSource a adj imag N j b mat)
    (power : a.registers 178144=((2^(26*(8*b)):ℕ):ℝ)^j)
    (coord : ∀ i<N,complexPlane imag (complexWord a.memory (a.indices (qrOrdinaryColumn adj)+2*i))=qrNextReal adj (mat imag) i j)
    (bounded : ∀ i<N,|qrNextReal adj (mat imag) i j|≤1)
    (input : a.indices (qrOrdinaryColumn adj)+2*N≤a.indices 31)
    (active : a.indices (qrActive adj imag)+N≤a.indices 31)
    (extra : a.indices (qrExtra adj imag)+(j+1)≤a.indices 31)
    (apart : a.indices (qrExtra adj imag)+(j+1)≤a.indices (qrActive adj imag) ∨ a.indices (qrActive adj imag)+N≤a.indices (qrExtra adj imag)) :
    ∃ t f,execute (qrAppendPlane adj imag) t a=some f ∧ Halted (qrAppendPlane adj imag) f ∧
      t≤N*(7*(26*(8*b))+26)+13*N+29 ∧
      planeResident adj (26*(8*b)) N (j+1) (groupMantissa (8*b):ℤ) (qrEntryInt b mat imag)
        (a.indices (qrExtra adj imag)) (a.indices (qrActive adj imag)) f.memory ∧
      (∀ x,x<a.indices 31 → x≠a.indices (qrExtra adj imag)+j → (x<a.indices (qrActive adj imag) ∨ a.indices (qrActive adj imag)+N≤x) → f.memory x=a.memory x):=by
  obtain ⟨g,setup,hs,reset⟩:=qr_append_setup adj imag a pc
  let c:={g with pc:=0}
  have cfg : QRAppendPorts a c adj imag:=by change QRAppendPorts a {g with pc:=0} adj imag;rw [reset];exact qr_append_ports a adj imag
  have bd : (2*N)^4≤2^(8*b):=src.budget.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨_,db,_,_,uBound⟩:=dyadic_target_choices N (8*b) src.positive bd
  have cap : 1≤(groupMantissa (8*b):ℝ)*groupMesh (8*b):=uBound
  have ep : 0<groupMesh (8*b):=by unfold groupMesh groupScale;positivity
  have old : planeResident adj (26*(8*b)) N j (groupMantissa (8*b):ℤ) (qrEntryInt b mat imag)
      (c.indices 178006) (c.indices 178004) c.memory:=by
    rw [cfg.extra,cfg.active,cfg.memory];exact src.stored
  have loc (i : ℕ) (hi : i<N) : c.indices 131071+i*c.indices 131072<c.indices 131073:=by
    rw [cfg.source,cfg.stride,cfg.top];cases imag <;> simp <;> omega
  have wrd (i : ℕ) (hi : i<N) : QuantArray.atWord c i=qrNextReal adj (mat imag) i j:=(cfg.word i).trans (coord i hi)
  have inside (i : ℕ) (hi : i<N) : -(groupMantissa (8*b):ℝ)*groupMesh (8*b)≤QuantArray.atWord c i ∧
      QuantArray.atWord c i≤(groupMantissa (8*b):ℝ)*groupMesh (8*b):=by
    rw [wrd i hi];have h:=abs_le.mp (bounded i hi);constructor <;> linarith
  have digits (i : ℕ) (hi : i<N) : meshInt (QuantArray.atWord c i) (groupMesh (8*b))=nextComponent adj (qrEntryInt b mat imag) i j:=by
    rw [wrd i hi];cases adj <;> rfl
  obtain ⟨t,f,go,hf,time,table,kept⟩:=quantized_extension adj c rfl N j (26*(8*b)) (groupMantissa (8*b)) (qrEntryInt b mat imag) (groupMesh (8*b))
    cfg.zero (cfg.bits.trans src.bits) (cfg.mesh.trans src.mesh) (cfg.limit.trans src.shift) (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using cfg.radix.trans src.radix)
    ep db (cfg.num.trans src.dim) loc inside digits cfg.start (cfg.dim.trans src.dim) cfg.unit (cfg.rank.trans src.rank)
    (cfg.bind.trans cfg.top.symm) (by rw [cfg.active,cfg.top];exact active) (by rw [cfg.extra,cfg.top];exact extra)
    (by rw [cfg.extra,cfg.active];exact apart) old (cfg.hword.trans src.shift) (cfg.dword.trans src.radix) (cfg.power.trans power) cfg.acc cfg.place
  rw [cfg.extra,cfg.active] at table kept
  rw [cfg.top,cfg.memory] at kept
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ setup hs go,halted_sequence _ _ _ hf,by omega,table,kept⟩
end NLARootBatch.Packed
end
