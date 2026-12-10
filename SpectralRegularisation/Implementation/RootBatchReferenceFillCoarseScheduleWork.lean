module

public import SpectralRegularisation.Implementation.RootBatchReferenceAdvanceSchedulePrefixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 17000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction
def fillCoarseSchedule (side:Bool):=indexedSpatialSweep (scheduleRankStep side)
def scheduleRankBill {k:ℕ} (x:Fin k→ℂ) (T top h j:ℕ):ℕ:=
  if ok:j<k then scheduleRankFee k T h top (neighborhoodDegree x h ⟨j,ok⟩) else 0
theorem fill_coarse_schedule {n d p floor top base T B E:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a:MachineState}
    (bk:@CoarseScheduleBook n d p floor top base T B E side x R a)(room:B≤E)(rad:∀ l,‖x l‖≤2)
    (lev:a.indices 190345=0)(row:a.indices 190521=0)(count:a.indices 190522=n-d)
    (height:a.indices 190524=T+1)(radix:a.registers 190368=1)(front:a.indices 31=E):
    ∃ t f,execute (fillCoarseSchedule side) t {a with pc:=0}=some f ∧ Halted (fillCoarseSchedule side) f ∧
      t≤(∑h∈Finset.range (T+1),((∑j∈Finset.range (n-d),(scheduleRankBill x T top h j+2))+9))+1 ∧
      SchedulePrefix bk (T+1) 0 f ∧ ∀ h (ht:h≤T)(j:Fin (n-d))(first:FirstCellRank x h j)
      v,v<T+1-h → ∀o:Fin (bk.win h ht j first).rows.length,PairTicket x (h+v) (bk.win h ht j first).rows[o.val]
        (pairScheduleBase B T (n-d) h j.val+2*(v*(bk.win h ht j first).rows.length+o.val)) f.memory:=by
  let I:=fun h j g=>SchedulePrefix bk h j g
  have init:I 0 0 a:=by
    refine ⟨lev,row,count,height,by simpa using radix,front,fun _ _ _=>rfl,fun _ _ _=>rfl,fun _ _=>rfl,?_⟩
    intro h _ j first before
    rcases before with lt|⟨_,lt⟩ <;> omega
  have step(h j:ℕ)(g:MachineState)(hl:h<T+1)(jl:j<n-d)(v:I h j g):
      ∃ t f,execute (scheduleRankStep side) t {g with pc:=0}=some f ∧ Halted (scheduleRankStep side) f ∧
      t≤scheduleRankBill x T top h j ∧ I h (j+1) f:=by
    obtain ⟨t,f,go,hf,price,done⟩:=advance_schedule_prefix bk ⟨j,jl⟩ v (by omega) room rad
    exact ⟨t,f,go,hf,by simpa only [scheduleRankBill,dif_pos jl] using price,done⟩
  obtain ⟨t,f,go,hf,price,val⟩:=run_indexed_spatial_sweep (scheduleRankStep side) (n-d) (T+1) I
    (scheduleRankBill x T top) (fun _ _ _ v st=>schedule_pc st v)
    (fun _ _ _ st=>⟨st.level,st.row,st.count,st.levels⟩) step (fun _ _ _ st=>schedule_next_level st) a init
  exact ⟨t,f,go,hf,price,val,fun h ht j first=>val.tickets h ht j first (Or.inl (by omega))⟩
end NLARootBatch.MomentGeometry
end
