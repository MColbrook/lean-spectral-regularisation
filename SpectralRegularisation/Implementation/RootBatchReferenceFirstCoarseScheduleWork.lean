module

public import SpectralRegularisation.Implementation.RootBatchReferenceSkipCoarseScheduleWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
theorem exact_window_stamp {n d p floor addr addr' top h:ℕ}{x:Fin (n-d)→ℂ}{j:Fin (n-d)}{R:ℕ→ℕ→ℂ}{m:ℕ→ℝ}
    (w:PublishedWindow p floor addr top x h j R m)(same:addr=addr'):
    ∃ v:PublishedWindow p floor addr' top x h j R m,v.rows=w.rows ∧ v.rowPtr=w.rowPtr:=by
  subst addr';exact ⟨w,rfl,rfl⟩
theorem first_coarse_schedule {n d p floor top h T base:ℕ} (side:Bool)(x:Fin (n-d)→ℂ)(j:Fin (n-d)){R:ℕ→ℕ→ℂ}
    (a:MachineState)(pc:a.pc=0)(sources:TicketSpatialSource x T base top a)(ready:SpatialLevelReady x h base a)
    (w:PublishedWindow p floor (recordOf side a) top x h j R a.memory)(hdr:recordOf side a+12≤top)
    (jit:a.indices 190521=j.val)(first:FirstCellRank x h j)(ht:h≤T)(before:top≤a.indices 191520)
    (stride:a.indices 191522=(T+1)*(n-d))(rad:∀ i,‖x i‖≤2):
    let S:=pairScheduleBase (a.indices 191520) T (n-d) h j.val
    let H:=T+1-h
    ∃ t f,execute (guardedCoarseSchedule side) t a=some f ∧ Halted (guardedCoarseSchedule side) f ∧
      t≤H*(w.rows.length*(38*Nat.clog 2 (n-d+1)+133)+10)+114+11*Nat.clog 2 (w.rowPtr+1)+11*Nat.clog 2 (w.rows.length+1) ∧
      f.indices 31=a.indices 191521 ∧ f.indices 190345=h ∧ f.registers 190368=a.registers 190368 ∧
      (∀ g,g<H → ∀ o:Fin w.rows.length,PairTicket x (h+g) w.rows[o.val] (S+2*(g*w.rows.length+o.val)) f.memory) ∧
      (∀ z,z<S ∨ S+2*(H*w.rows.length)≤z → f.memory z=a.memory z) ∧
      (∀ k,coarseScheduleIx k → k∉rankIndexChanges → f.indices k=a.indices k) ∧
      ∀ k,coarseScheduleRx k → k∉rankRealChanges → f.registers k=a.registers k:=by
  classical
  intro S H
  obtain ⟨t,b,pre,hb,time,bm,_,flag,_,zero,bi,br⟩:=prepare_spatial_rank x h base j a pc ready jit
  let e:MachineState:={b with pc:=0}
  have transport:∀ k,k∈ticketSourcePorts → k∉rankIndexChanges:=by decide +kernel
  have source:TicketSpatialSource x T base top e:=sources.transport (fun v hk=>bi v (transport v hk)) (fun z _=>congrFun bm z)
  have addr:recordOf side e=recordOf side a:=by
    unfold recordOf;change descriptorAddress (b.indices _) (b.indices _) (b.indices _) (b.indices _)=_
    rw [bi (gramDirectoryPort side) (by cases side <;> decide),bi 190522 (by decide),bi 190345 (by decide),bi 190521 (by decide)]
  let temp:=cachedWindowCopy w hdr (fun z _=>congrFun bm z)
  obtain ⟨win,eq,wptr⟩:=exact_window_stamp temp addr.symm
  change win.rows=w.rows at eq
  change win.rowPtr=w.rowPtr at wptr
  obtain ⟨v,f,go,hf,bill,front,level,power,all,frame,ix,re⟩:=write_coarse_schedule side x j e rfl source win
    ((bi _ (by decide)).trans ready.level) ((bi _ (by decide)).trans jit) ((br _ (by decide)).trans ready.radix)
    ht ((bi 191520 (by decide)).symm ▸ before) ((bi 191522 (by decide)).trans stride) rad
  have active:=spatial_branch_true (writeCoarseSchedule side) e f v rfl (flag.mpr first) zero go hf
  let fin:={f with pc:=1+(writeCoarseSchedule side).length}
  have halt:Halted (spatialBranch (writeCoarseSchedule side)) fin:=active.2
  have baseEq:e.indices 191520=a.indices 191520:=bi _ (by decide)
  rw [eq,wptr] at bill
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ pre hb active.1,halted_sequence _ _ _ halt,?_,
    front.trans (bi _ (by decide)),level,power.trans (br _ (by decide)),?_,?_,?_,?_⟩
  · change v≤H*(w.rows.length*(38*Nat.clog 2 (n-d+1)+133)+10)+75+11*Nat.clog 2 (w.rowPtr+1)+11*Nat.clog 2 (w.rows.length+1) at bill
    change t+1+(1+v+1)≤_;omega
  · intro k fit o
    obtain ticket:=all k fit (Fin.cast (congrArg List.length eq).symm o)
    simpa only [eq,baseEq,Fin.val_cast,S,relocateState] using ticket
  · intro z src
    exact (frame z (by simpa only [eq,baseEq,S,H] using src)).trans (congrFun bm z)
  · intro k pass keep;exact (ix k pass).trans (bi k keep)
  · intro k pass keep;exact (re k pass).trans (br k keep)
end NLARootBatch.MomentGeometry
end
