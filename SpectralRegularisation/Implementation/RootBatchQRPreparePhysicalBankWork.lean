module

public import SpectralRegularisation.Implementation.RootBatchQRRebuildLiveColumnWork
public import SpectralRegularisation.Implementation.RootBatchQRPrecisionBranchExecutionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLARootMixedQR

def qrPrepareBank:=qrPrecisionDispatch qrRebuildLive
structure QRPreparedBank {N j : ℕ} (a f : MachineState) (b B : ℕ) (Q : Matrix (Fin N) (Fin j) ℂ) (R : Matrix (Fin j) (Fin j) ℂ) : Prop where
  table : MatchedQRBank f b Q
  persistent : DenseFactors Q R f
  placement : QRPlanePlacement f N B
  frontier : a.indices 31≤f.indices 31
  memory : ∀ x,x<a.indices 31 → (x<B ∨ B+8*N≤x) → f.memory x=a.memory x
  qbase : f.indices 178110=a.indices 178110
  rbase : f.indices 178111=a.indices 178111
  source : f.indices 178120=a.indices 178120
  bits : f.indices 178103=b
  high : ∀ k,178217≤k → f.indices k=a.indices k

theorem prepare_physical_qr_bank {N j b B : ℕ} (a : MachineState) (pc : a.pc=0) {Q : Matrix (Fin N) (Fin j) ℂ} {R : Matrix (Fin j) (Fin j) ℂ}
    (dim : a.indices 178100=N) (rank : a.indices 178101=j) (bits : a.indices 178103=b) (positive : 1≤N) (budget : (2*N)^4≤2^b)
    (factor : DenseFactors Q R a) (unit : UnitColumns Q) (place : QRPlanePlacement a N B) (order : B+8*N≤a.indices 178110)
    (old : 0<j → ∃ b0,MatchedQRBank a b0 Q) :
    ∃ t f,execute qrPrepareBank t a=some f ∧ Halted qrPrepareBank f ∧ QRPreparedBank a f b B Q R ∧
      (qrNeedRebuild a → t≤j*(qrReplayCost N b+2)+(40*N+12*b+108)+6) ∧ (¬qrNeedRebuild a → t≤6):=by
  let c:=qrCheckedPrecision a
  have fr : QRTableFrame a c:=qr_precision_guard_frame a
  have ix (k : ℕ) (p : k≠178207) (q : k≠178208) (r : k≠178209):c.indices k=a.indices k:=by
    simp only [c,qrCheckedPrecision,Function.update_of_ne p,Function.update_of_ne q,Function.update_of_ne r]
  have cap:=ix 31 (by decide) (by decide) (by decide)
  have qp:=ix 178110 (by decide) (by decide) (by decide)
  have rp:=ix 178111 (by decide) (by decide) (by decide)
  have inp:=ix 178120 (by decide) (by decide) (by decide)
  have bi:=(ix 178103 (by decide) (by decide) (by decide)).trans bits
  by_cases need : qrNeedRebuild a
  · obtain ⟨u,z,go,hz,ct,bank,dense,loc,top,keep,pq,pr,src,sz,high⟩:=rebuild_live_qr c rfl
      ((ix _ (by decide) (by decide) (by decide)).trans dim) ((ix _ (by decide) (by decide) (by decide)).trans rank) bi
      positive budget (dense_factors_transport factor fr) unit (place.transport fr) (qp ▸ order)
    obtain ⟨t,run,hh,time⟩:=execute_qr_precision_branch qrRebuildLive a z pc need u go hz
    let f:=relocateState 6 z
    have ff : QRTableFrame z f:=⟨le_rfl,fun _ _=>rfl,fun _ _ _ _ _=>rfl,fun _ _=>rfl⟩
    exact ⟨t,f,run,hh,⟨bank.transport ff,dense_factors_transport dense ff,loc.transport ff,by change _≤z.indices 31;omega,
      fun x hx out=>keep x (cap ▸ hx) out,pq.trans qp,pr.trans rp,src.trans inp,sz,fun k hk=>(high _ hk).trans (ix _ (by omega) (by omega) (by omega))⟩,
      fun _=>by omega,fun no=>(no need).elim⟩
  · have yes : 0<j:=by unfold qrNeedRebuild at need;omega
    obtain ⟨b0,bank⟩:=old yes
    have eq : b=b0:=by
      obtain ⟨mat,tabs,_,_⟩:=bank
      have width:=(tabs false).bits
      unfold qrNeedRebuild at need;omega
    subst b0
    obtain ⟨run,hh⟩:=(qr_guard_paths qrRebuildLive a pc).2 need
    let f:={c with pc:=6+qrRebuildLive.length}
    have ff : QRTableFrame a f:=⟨fr.frontier,fr.oldmem,fr.indices,fr.reals⟩
    exact ⟨6,f,run,hh,⟨bank.transport ff,dense_factors_transport factor ff,place.transport ff,ff.frontier,
      fun _ _ _=>rfl,qp,rp,inp,bi,fun k hk=>ix _ (by omega) (by omega) (by omega)⟩,fun on=>(need on).elim,fun _=>le_rfl⟩
end NLARootBatch.Packed
end
