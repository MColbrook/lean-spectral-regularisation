module

public import SpectralRegularisation.Implementation.RootBatchQRReplayColumnWork
public import SpectralRegularisation.Implementation.RootBatchQRGeometricRebuildCostWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANodewiseQuotient

/-- All source information refers to the original dense Q snapshot. -/
structure QRReplayInputs (a : MachineState) (N m B : ℕ) (mat : Bool→Bool→ℕ→ℕ→ℝ) : Prop where
  limit : m≤N
  afterBank : B+8*N≤a.indices 178110
  span : ∀ j,j<m → qrDenseColumnBase a N j+2*N≤a.indices 31
  source : ∀ j,j<m → ∀ adj imag,∀ i<N,complexPlane imag
    (if adj then star (complexWord a.memory (qrDenseColumnBase a N j+2*i)) else complexWord a.memory (qrDenseColumnBase a N j+2*i))=
    qrNextReal adj (mat adj imag) i j
  bounded : ∀ adj imag,∀ i,i<(if adj then m else N) → ∀ k,k<(if adj then N else m) → |mat adj imag i k|≤1

structure QRReplayState (a s : MachineState) (N j b B : ℕ) (mat : Bool→Bool→ℕ→ℕ→ℝ) : Prop where
  bank : ∀ adj,QRTableSource s adj N j b (mat adj)
  placement : QRPlanePlacement s N B
  frontier : s.indices 31=a.indices 31+2*N*j
  before : ∀ x,x<a.indices 31 → (x<B ∨ B+8*N≤x) → s.memory x=a.memory x
  qbase : s.indices 178110=a.indices 178110
  rbase : s.indices 178111=a.indices 178111
  bits : s.indices 178103=a.indices 178103
  high : ∀ k,178162≤k → s.indices k=a.indices k

theorem qr_replay_prefix_step {N m j b B : ℕ} {a s : MachineState} {mat : Bool→Bool→ℕ→ℕ→ℝ}
    (valid : QRReplayInputs a N m B mat) (cur : QRReplayState a s N j b B mat) (lt : j<m) (pc : s.pc=0) :
    ∃ t f,execute qrReplayColumn t s=some f ∧ Halted qrReplayColumn f ∧
      t≤qrReplayCost N b ∧ QRReplayState a {f with pc:=0} N (j+1) b B mat:=by
  have base : qrDenseColumnBase s N j=qrDenseColumnBase a N j:=by simp only [qrDenseColumnBase,cur.qbase]
  have after : B+8*N≤qrDenseColumnBase a N j:=by unfold qrDenseColumnBase;have h:=valid.afterBank;omega
  have span:=valid.span j lt
  have cap : a.indices 31≤s.indices 31:=by rw [cur.frontier];omega
  have word (i : ℕ) (hi : i<N) :
      complexWord s.memory (qrDenseColumnBase s N j+2*i)=complexWord a.memory (qrDenseColumnBase a N j+2*i):=by
    rw [base];unfold complexWord
    rw [cur.before _ (by omega) (Or.inr (by omega)),cur.before _ (by omega) (Or.inr (by omega))]
  have source (adj imag : Bool) (i : ℕ) (hi : i<N) :
      complexPlane imag (if adj then star (complexWord s.memory (qrDenseColumnBase s N j+2*i)) else complexWord s.memory (qrDenseColumnBase s N j+2*i))=
        qrNextReal adj (mat adj imag) i j:=by rw [word i hi];exact valid.source j lt adj imag i hi
  have bounded (adj imag : Bool) : ∀ i,i<(if adj then j+1 else N) → ∀ k,k<(if adj then N else j+1) → |mat adj imag i k|≤1:=by
    cases adj <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> intro i hi k hk
    · exact valid.bounded false imag i hi k (lt_of_lt_of_le hk lt)
    · exact valid.bounded true imag i (lt_of_lt_of_le hi lt) k hk
  obtain ⟨t,f,run,hh,time,rank,banks,place,top,old,qp,bt,rp,ix,_⟩:=qr_replay_column s pc mat cur.bank cur.placement (lt_of_lt_of_le lt valid.limit)
    (base ▸ after) (base ▸ span.trans cap) source bounded
  refine ⟨t,f,run,hh,time,?_⟩
  refine ⟨fun adj=>?_,⟨place.pointers,place.room⟩,?_,fun x hx out=>(old x (hx.trans_le cap) out).trans (cur.before x hx out),
    qp.trans cur.qbase,rp.trans cur.rbase,bt.trans cur.bits,fun k hk=>(ix k hk).trans (cur.high k hk)⟩
  · exact ⟨(banks adj).dim,(banks adj).rank,(banks adj).small,(banks adj).positive,(banks adj).budget,(banks adj).bits,
      (banks adj).mesh,(banks adj).shift,(banks adj).radix,(banks adj).power,(banks adj).entries,(banks adj).cols,(banks adj).biases,(banks adj).stored⟩
  · change f.indices 31=_;rw [top,cur.frontier,Nat.mul_succ,Nat.add_assoc]
end NLARootBatch.Packed
end
