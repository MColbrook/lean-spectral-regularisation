module

public import SpectralRegularisation.Implementation.RootBatchQRRankSaveFrameWork
public import SpectralRegularisation.Implementation.RootBatchQRRealDenseInputsWork
public import SpectralRegularisation.Implementation.RootBatchQRDenseAboveBankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootMixedQR

def qrRebuildLive:=sequenceProgram qrSaveRank (sequenceProgram qrRebuildAtPrecision qrRestoreInput)

theorem rebuild_live_qr {N j b B : ℕ} (a : MachineState) (pc : a.pc=0) {Q : Matrix (Fin N) (Fin j) ℂ} {R : Matrix (Fin j) (Fin j) ℂ}
    (dim : a.indices 178100=N) (rank : a.indices 178101=j) (bits : a.indices 178103=b) (positive : 1≤N) (budget : (2*N)^4≤2^b)
    (factor : DenseFactors Q R a) (unit : UnitColumns Q) (place : QRPlanePlacement a N B) (order : B+8*N≤a.indices 178110) :
    ∃ t f,execute qrRebuildLive t a=some f ∧ Halted qrRebuildLive f ∧ t≤j*(qrReplayCost N b+2)+(40*N+12*b+108) ∧
      MatchedQRBank f b Q ∧ DenseFactors Q R f ∧ QRPlanePlacement f N B ∧ f.indices 31=a.indices 31+2*N*j ∧
      (∀ x,x<a.indices 31 → (x<B ∨ B+8*N≤x) → f.memory x=a.memory x) ∧
      f.indices 178110=a.indices 178110 ∧ f.indices 178111=a.indices 178111 ∧
      f.indices 178120=a.indices 178120 ∧ f.indices 178103=b ∧ ∀ k,178217≤k → f.indices k=a.indices k:=by
  obtain ⟨save,hs⟩:=qr_save_rank a pc
  let c:={qrRankSnapshot a with pc:=0}
  have sc : QRTableFrame a c:=let h:=qr_save_frame a;⟨h.frontier,h.oldmem,h.indices,h.reals⟩
  have same (k : ℕ) (p : k≠178170) (q : k≠178215) (r : k≠178216) : c.indices k=a.indices k:=by
    simp only [c,qrRankSnapshot,Function.update_of_ne p,Function.update_of_ne q,Function.update_of_ne r]
  have target : c.indices 178170=j:=by simp [c,qrRankSnapshot,rank]
  have qbase:=same 178110 (by decide) (by decide) (by decide)
  have rbase:=same 178111 (by decide) (by decide) (by decide)
  have frontier:=same 31 (by decide) (by decide) (by decide)
  have before:=dense_factors_transport factor sc
  obtain ⟨inputs,pr,ad⟩:=qr_inputs_of_dense_factors before unit (qbase ▸ order)
  obtain ⟨u,g,go,hg,time,tab,loc,top,keep,qp,rp,bt,_,high⟩:=rebuild_at_precision c rfl (qrDensePlanes c N) target
    ((same _ (by decide) (by decide) (by decide)).trans dim)
    ((same _ (by decide) (by decide) (by decide)).trans bits) positive budget (place.transport sc) inputs
  let d:={g with pc:=0}
  have dbank : MatchedQRBank d b Q:=⟨qrDensePlanes c N,fun adj=>⟨(tab adj).dim,(tab adj).rank,(tab adj).small,(tab adj).positive,
    (tab adj).budget,(tab adj).bits,(tab adj).mesh,(tab adj).shift,(tab adj).radix,(tab adj).power,(tab adj).entries,
    (tab adj).cols,(tab adj).biases,(tab adj).stored⟩,pr,ad⟩
  have dloc : QRPlanePlacement d N B:=⟨loc.pointers,loc.room⟩
  have dtop : d.indices 31=a.indices 31+2*N*j:=by change g.indices 31=_;rw [top,frontier]
  have old (x : ℕ) (hx : x<a.indices 31) (out : x<B ∨ B+8*N≤x) : d.memory x=a.memory x:=
    keep x (frontier ▸ hx) out
  have dq : d.indices 178110=a.indices 178110:=qp.trans qbase
  have dr : d.indices 178111=a.indices 178111:=rp.trans rbase
  have dense:=qr_dense_above_bank factor order dq dr (by omega) old
  obtain ⟨endRun,he⟩:=qr_restore_input d rfl
  have finalFrame:=qr_restore_frame d
  have ptr : (qrRestoredInput d).indices 178120=a.indices 178120:=by
    change d.indices 178215+d.indices 178216=_
    change g.indices 178215+g.indices 178216=_
    rw [high _ (by decide),high _ (by decide)]
    simp [c,qrRankSnapshot]
  have trace:=execute_sequence _ _ _ _ _ _ _ save hs (execute_sequence _ _ _ _ _ _ _ go hg endRun)
  let f:=relocateState qrSaveRank.length (relocateState qrRebuildAtPrecision.length (qrRestoredInput d))
  have ff : QRTableFrame d f:=⟨finalFrame.frontier,finalFrame.oldmem,finalFrame.indices,finalFrame.reals⟩
  exact ⟨_,f,trace,halted_sequence _ _ _ (halted_sequence _ _ _ he),by omega,dbank.transport ff,
    dense_factors_transport dense ff,dloc.transport ff,by change (qrRestoredInput d).indices 31=_;simpa [qrRestoredInput] using dtop,
    old,by change (qrRestoredInput d).indices 178110=_;simpa [qrRestoredInput] using dq,by change (qrRestoredInput d).indices 178111=_;simpa [qrRestoredInput] using dr,ptr,by change (qrRestoredInput d).indices 178103=_;simpa [qrRestoredInput,d] using bt,
    fun k hk=>by change (qrRestoredInput d).indices k=_;simp only [qrRestoredInput,Function.update_of_ne (show k≠178120 by omega)];
                 exact (high _ (by omega)).trans (same _ (by omega) (by omega) (by omega))⟩
end NLARootBatch.Packed
end
