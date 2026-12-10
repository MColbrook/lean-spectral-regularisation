module

public import SpectralRegularisation.Implementation.RootBatchQRReadDenseColumnWork
public import SpectralRegularisation.Implementation.RootBatchQRAdvanceBankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient
def qrReplayColumn:=sequenceProgram qrReadColumn qrAdvanceBank
theorem qr_replay_column {N j b B : ℕ} (a : MachineState) (pc : a.pc=0) (mat : Bool→Bool→ℕ→ℕ→ℝ)
    (bank : ∀ adj,QRTableSource a adj N j b (mat adj))
    (place : QRPlanePlacement a N B) (lt : j<N)
    (afterBank : B+8*N≤qrDenseColumnBase a N j) (live : qrDenseColumnBase a N j+2*N≤a.indices 31)
    (source : ∀ adj imag,∀ i<N,complexPlane imag (if adj then star (complexWord a.memory (qrDenseColumnBase a N j+2*i))
      else complexWord a.memory (qrDenseColumnBase a N j+2*i))=qrNextReal adj (mat adj imag) i j)
    (bounded : ∀ adj imag,∀ i,i<(if adj then j+1 else N) → ∀ k,k<(if adj then N else j+1) → |mat adj imag i k|≤1):
    ∃ t f,execute qrReplayColumn t a=some f ∧ Halted qrReplayColumn f ∧
      t≤49*N+58+4*(N*(7*(26*(8*b))+26)+13*N+30) ∧ f.indices 178101=j+1 ∧
      (∀ adj,QRTableSource f adj N (j+1) b (mat adj)) ∧ QRPlanePlacement f N B ∧ f.indices 31=a.indices 31+2*N ∧
      (∀ x,x<a.indices 31 → (x<B ∨ B+8*N≤x) → f.memory x=a.memory x) ∧
      f.indices 178110=a.indices 178110 ∧ f.indices 178103=a.indices 178103 ∧ f.indices 178111=a.indices 178111 ∧
      (∀ k,178162≤k → f.indices k=a.indices k) ∧ (∀ k,178100≤k → k≠178144 → f.registers k=a.registers k):=by
  let ref:=bank false
  obtain ⟨t,g,read,hr,tr,ordinary,adjoint,top,raw,conj,fr,off⟩:=qr_read_dense_column a pc (N:=N) (j:=j) ref.dim ref.rank live
  let c:={g with pc:=0}
  have cf : QRTableFrame a c:=⟨fr.frontier,fr.oldmem,fr.indices,fr.reals⟩
  have liveBank (adj : Bool):QRTableSource c adj N j b (mat adj):=(bank adj).transport cf
  have tabs : QRPlanePlacement c N B:=by
    refine ⟨?_,place.room.trans cf.frontier⟩;intro x y z;rw [←place.pointers x y z]
    apply cf.indices <;> cases x <;> cases y <;> cases z <;> decide
  have val (adj imag : Bool) (i : ℕ) (hi : i<N) : complexPlane imag (complexWord c.memory (c.indices (qrOrdinaryColumn adj)+2*i))=
      qrNextReal adj (mat adj imag) i j:=by
    cases adj
    · change complexPlane imag (complexWord g.memory (g.indices 178160+2*i))=_
      rw [raw i hi];exact source false imag i hi
    · change complexPlane imag (complexWord g.memory (g.indices 178161+2*i))=_
      rw [conj i hi];exact source true imag i hi
  have cover (adj : Bool) (imag : Bool) (i : ℕ) (hi : i<N) : |qrNextReal adj (mat adj imag) i j|≤1:=by
    cases adj
    · exact bounded false imag i hi j (by simp)
    · exact bounded true imag j (by simp) i hi
  have cur:=liveBank false
  have inputs : QRAppendSet c N j b B mat:=by
    refine ⟨tabs,cur.dim,cur.rank,lt,cur.positive,cur.budget,cur.bits,cur.mesh,cur.shift,cur.radix,
      (liveBank true).power,?_,?_,val,cover,?_⟩
    · intro adj;cases adj
      · exact ordinary ▸ afterBank
      · exact adjoint ▸ place.room
    · intro adj;cases adj
      · change g.indices 178160+2*N≤g.indices 31;rw [ordinary,top];omega
      · change g.indices 178161+2*N≤g.indices 31;rw [adjoint,top]
    · rintro ⟨x,y⟩;exact ((liveBank x).one_plane y).stored
  obtain ⟨u,f,go,hh,ct,rank,banks,loc,cap,keep,ix,re⟩:=advance_qr_bank c rfl mat inputs (liveBank false).power bounded
  have combined:=execute_sequence _ _ _ _ _ _ _ read hr go
  refine ⟨_,_,combined,halted_sequence _ _ _ hh,by omega,rank,?_,⟨loc.pointers,loc.room⟩,cap.trans top,?_,?_,?_,?_,?_,?_⟩
  · intro adj;exact ⟨(banks adj).dim,(banks adj).rank,(banks adj).small,(banks adj).positive,(banks adj).budget,
      (banks adj).bits,(banks adj).mesh,(banks adj).shift,(banks adj).radix,(banks adj).power,(banks adj).entries,
      (banks adj).cols,(banks adj).biases,(banks adj).stored⟩
  · intro x hx outside;exact (keep x (hx.trans_le cf.frontier) outside).trans (fr.oldmem x hx)
  · exact (ix _ (by decide) (by decide)).trans (cf.indices _ (by decide) (by decide) (by decide) (by decide))
  · exact (ix _ (by decide) (by decide)).trans (cf.indices _ (by decide) (by decide) (by decide) (by decide))
  · exact (ix _ (by decide) (by decide)).trans (cf.indices _ (by decide) (by decide) (by decide) (by decide))
  · intro k hk;exact (ix k (by omega) (by omega)).trans (off k hk)
  · intro k hk ne;exact (re k hk ne).trans (cf.reals k hk)
end NLARootBatch.Packed
end
