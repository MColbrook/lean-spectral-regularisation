module

public import SpectralRegularisation.Implementation.RootBatchQRAppendProgressWork
public import SpectralRegularisation.Implementation.RootBatchQRSeparateSliceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
theorem next_stored_plane {a s : MachineState} {N j b B : ℕ} {mat : Bool→Bool→ℕ→ℕ→ℝ} {done : List QRPlaneKey}
    (book : QRAppendSet a N j b B mat) (prior : QRAppendProgress a s N j b B mat done)
    (pc : s.pc=0) (key : QRPlaneKey) (fresh : key∉done) :
    ∃ t f,execute (qrAppendPlane key.1 key.2) t s=some f ∧ Halted (qrAppendPlane key.1 key.2) f ∧
      t≤N*(7*(26*(8*b))+26)+13*N+29 ∧ QRAppendProgress a f N j b B mat (key::done):=by
  have extra : s.indices (qrExtra key.1 key.2)=a.indices (qrExtra key.1 key.2):=
    prior.high _ (by rcases key with ⟨x,y⟩;cases x <;> cases y <;> decide)
  have active : s.indices (qrActive key.1 key.2)=a.indices (qrActive key.1 key.2):=
    prior.high _ (by rcases key with ⟨x,y⟩;cases x <;> cases y <;> decide)
  have input : s.indices (qrOrdinaryColumn key.1)=a.indices (qrOrdinaryColumn key.1):=
    prior.high _ (by cases key.1 <;> decide)
  have src : QRAppendOneSource s key.1 key.2 N j b (mat key.1):=by
    refine ⟨(prior.high _ (by decide)).trans book.dim,(prior.high _ (by decide)).trans book.rank,book.pos,book.budget,
      (prior.high _ (by decide)).trans book.bits,(prior.re _ (by decide)).trans book.mesh,
      (prior.re _ (by decide)).trans book.shift,(prior.re _ (by decide)).trans book.radix,?_⟩
    rw [extra,active];have old:=prior.tables key;simpa only [if_neg fresh,qrPlaneData] using old
  have ar : a.indices (qrActive key.1 key.2)+N≤a.indices 31:=
    (book.placement.span key.1 key.2 false).trans book.placement.room
  have exr : a.indices (qrExtra key.1 key.2)+N≤a.indices 31:=
    (book.placement.span key.1 key.2 true).trans book.placement.room
  have sep : a.indices (qrExtra key.1 key.2)+N≤a.indices (qrActive key.1 key.2) ∨
      a.indices (qrActive key.1 key.2)+N≤a.indices (qrExtra key.1 key.2):=
    book.placement.apart (x:=key.1) (y:=key.2) (z:=true) (x':=key.1) (y':=key.2) (z':=false) (by simp)
  have less:=book.less
  obtain ⟨t,f,go,hh,clk,tab,keep⟩:=qr_append_actual_plane s pc key.1 key.2 (mat key.1) src
    ((prior.re _ (by decide)).trans book.pow)
    (fun i hi=>by rw [saved_ordinary_column book prior _ i hi];exact book.values _ _ i hi) (book.bounded _ _)
    (by rw [input,prior.top];exact book.input _) (by rw [active,prior.top];exact ar)
    (by rw [extra,prior.top];omega) (by rw [extra,active];omega)
  obtain ⟨top,ix,re⟩:=qr_append_high _ _ go
  rw [extra,active] at keep tab;rw [prior.top] at keep
  refine ⟨t,f,go,hh,clk,top.trans prior.top,fun k hk=>(ix k hk).trans (prior.high k hk),
    fun k hk=>(re k hk).trans (prior.re k hk),?_,?_⟩
  · intro x hx out
    have ⟨ne,apart⟩:=outside_all_planes book.placement key out less
    exact (keep x hx ne apart).trans (prior.outside x hx out)
  · intro k;by_cases eq : k=key
    · subst k;simpa [qrPlaneData] using tab
    · have was:=prior.tables k
      have unchanged : (if k∈key::done then j+1 else j)=(if k∈done then j+1 else j):=by simp [eq]
      rw [unchanged]
      apply plane_resident_words was
      · intro i hi
        have hN : i<N:=by split at hi <;> omega
        have ⟨low,ne,away⟩:=outside_next_plane book.placement key k true eq hN less
        exact keep _ low ne away
      · intro i hi
        have ⟨low,ne,away⟩:=outside_next_plane book.placement key k false eq hi less
        exact keep _ low ne away
end NLARootBatch.Packed
end
