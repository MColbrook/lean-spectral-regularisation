module

public import SpectralRegularisation.Implementation.RootBatchReferenceCurrentScheduleInputsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFeaturePreviousWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction
theorem ticket_word_fits {S H w v o:ℕ} (iv:v<H)(io:o<w):
    S+2*(v*w+o)+2≤S+2*(H*w):=by
  have cap:=Nat.mul_le_mul_right w iv
  change (v+1)*w≤H*w at cap
  rw [Nat.add_mul,Nat.one_mul] at cap
  omega
theorem advance_schedule_prefix {n d p floor top base T B E h:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a g:MachineState}
    (bk:@CoarseScheduleBook n d p floor top base T B E side x R a)(j:Fin (n-d))(v:SchedulePrefix bk h j.val g)
    (hl:h≤T)(room:B≤E)(rad:∀ l,‖x l‖≤2):
    ∃ t f,execute (scheduleRankStep side) t {g with pc:=0}=some f ∧ Halted (scheduleRankStep side) f ∧
      t≤scheduleRankFee (n-d) T h top (neighborhoodDegree x h j) ∧ SchedulePrefix bk h (j.val+1) f:=by
  classical
  let pc:MachineState:={g with pc:=0}
  have state:SchedulePrefix bk h j.val pc:=schedule_pc v 0
  obtain ⟨src,ready,hdr,ws,same⟩:=current_coarse_schedule bk j state hl room
  obtain ⟨t,f,go,hf,cost,front,rank,lev,rx,all,frame,ix,rr⟩:=execute_schedule_rank side x j pc rfl src ready ws hdr state.row hl
    bk.before ((state.ix _ (by decide +kernel) (by decide)).trans bk.area) ((state.ix _ (by decide +kernel) (by decide)).trans bk.limit)
    state.front ((state.ix _ (by decide +kernel) (by decide)).trans bk.stride) rad
  refine ⟨t,f,go,hf,cost,⟨lev,rank,(ix _ (by decide +kernel)).trans state.count,(ix _ (by decide +kernel)).trans state.levels,
    rx.trans state.radix,front,fun z k neq=>(ix z k).trans (state.ix z k neq),fun z k neq=>(rr z k).trans (state.reals z k neq),?_,?_⟩⟩
  · intro z low
    have baseLow:B≤pairScheduleBase B T (n-d) h j.val:=Nat.le_add_right _ _
    exact (frame z (Or.inl (low.trans_le baseLow))).trans (state.frozen z low)
  · intro u ul i first earlier w wl o
    by_cases now:u=h ∧ i=j
    · rcases now with ⟨rfl,rfl⟩
      have eq:=same first
      let m:Fin (ws first).rows.length:=⟨o.val,by rw [eq];exact o.isLt⟩
      have found:=all first w wl m
      simpa only [m,eq] using found
    · have before:featureEarlier h j.val u i.val:=by
        unfold featureEarlier at earlier ⊢
        by_cases hit:u=h
        · subst u;have different:i.val≠j.val:=fun e=>now ⟨rfl,Fin.ext e⟩;omega
        · omega
      let old:=bk.win u ul i first
      have size:old.rows.length≤n-d:=by simpa only [Fintype.card_fin] using List.Nodup.length_le_card old.uniqueR
      have sep:=pair_schedule_region_before (T:=T) B size (feature_earlier_order i before)
      have inside:=ticket_word_fits (S:=pairScheduleBase B T (n-d) u i.val) wl o.isLt
      apply (state.tickets u ul i first before w wl o).transport
      intro z _ z2
      exact frame z (Or.inl ((z2.trans_le inside).trans_le sep))
end NLARootBatch.MomentGeometry
end
