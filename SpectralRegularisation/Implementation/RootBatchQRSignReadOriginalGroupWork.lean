module

public import SpectralRegularisation.Implementation.RootBatchQRSignReserveRawGroupWork
public import SpectralRegularisation.Implementation.RootBatchQRSignGatherAllRowsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARealRegisterFrames
def signReadOriginalGroup (side : Bool):=sequenceProgram signReserve (signGatherScan side)

theorem sign_gather_bits (side : Bool) {a f : MachineState} {t : ℕ} (run : execute (signGatherScan side) t a=some f):
    f.indices 178103=a.indices 178103:=by
  apply execute_keeps_index _ _ _ _ _ _ run;cases side <;> unfold programKeepsIndex <;> decide +kernel

theorem sign_read_original_group (a : MachineState) (pc : a.pc=0) (side : Bool) (n m : ℕ) (lab : ℕ→ℕ)
    (dim : a.indices 179000=n) (total : a.indices 179001=m) (npos : 0<n)
    (labels : ∀ i<m,a.memory (signLabelAddr a i)=(lab i:ℝ))
    (stored : ∀ i<m,signLabelAddr a i<a.indices 31)
    (source : a.indices (signOriginalMatrixPort side)+2*(n*n)≤a.indices 31) (bounds : ∀ i<m,lab i<n) :
    ∃ t f,execute (signReadOriginalGroup side) t a=some f ∧ Halted (signReadOriginalGroup side) f ∧
      t≤m*(28*n+64+11*Nat.clog 2 (n+1))+9 ∧ f.indices 179011=m ∧ f.indices 179000=n ∧ f.indices 179001=m ∧
      f.indices 179031=a.indices 31+2*n ∧ f.indices 31=f.indices 179031+2*(m*n) ∧ f.indices 178103=a.indices 178103 ∧
      (∀ i<m,∀ k<n,NLAPolynomialDegree.readComplex f.memory (f.indices 179031) (i*n+k)=signOriginalEntry a side n (lab i) k) ∧
      ∀ x,x<a.indices 31 → f.memory x=a.memory x:=by
  obtain ⟨pre,hp,z,o,base,cap,mem,ix⟩:=sign_reserve a pc
  let c:={signReserved a with pc:=0}
  have eqi (k : ℕ) (h0 : k≠179011) (h1 : k≠179014) (h2 : k≠179040) (h3 : k≠179041) (h4 : k≠179031) (h5 : k≠179042) (h6 : k≠31) :
      c.indices k=a.indices k:=ix k h0 h1 h2 h3 h4 h5 h6
  have cd : c.indices 179000=n:=(eqi _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans dim
  have cm : c.indices 179001=m:=(eqi _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans total
  have cp : c.indices 179031=a.indices 31+2*n:=by simpa only [dim] using base
  have top : c.indices 31=c.indices 179031+2*(m*n):=by simpa [total,dim] using cap
  have copy : c.memory=a.memory:=mem
  have labaddr (i : ℕ) : signLabelAddr c i=signLabelAddr a i:=by
    unfold signLabelAddr;rw [eqi 179012 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      eqi 179010 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  have port : c.indices (signOriginalMatrixPort side)=a.indices (signOriginalMatrixPort side):=by apply eqi <;> cases side <;> decide
  have valid : SignGatherInput c side lab n m:=by
    refine ⟨cd,?_,?_,?_,bounds⟩
    · intro i hi;rw [copy,labaddr];exact labels i hi
    · intro i hi;rw [labaddr,cp];have h:=stored i hi;omega
    · rw [port,cp];omega
  obtain ⟨v,f,go,hh,ct,ind,fr,words,old,hi⟩:=gather_sign_group_originals c rfl side n m lab valid npos z cm o
  have base' : f.indices 179031=c.indices 179031:=hi _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have bit := (sign_gather_bits side go).trans (eqi _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ pre hp go,halted_sequence _ _ _ hh,by omega,ind,
    (hi _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans cd,
    (hi _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans cm,
    base'.trans cp,?_,bit,?_,?_⟩
  · change f.indices 31=f.indices 179031+_;rw [base',fr,top]
  · intro i ii k kk;change NLAPolynomialDegree.readComplex f.memory (f.indices 179031) _=_
    rw [base',words i ii k kk];unfold signOriginalEntry;rw [copy,port]
  · intro x hx;exact (old x (Or.inl (by omega))).trans (congrFun copy x)
end NLARootBatch.Packed
end
