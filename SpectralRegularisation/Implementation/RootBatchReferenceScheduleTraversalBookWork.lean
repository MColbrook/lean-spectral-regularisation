module

public import SpectralRegularisation.Implementation.RootBatchReferenceExecuteScheduleRankWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFeatureTraversalStateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
structure CoarseScheduleBook {n d p floor top base T B E:ℕ}(side:Bool)(x:Fin (n-d)→ℂ)(R:ℕ→ℕ→ℂ)(a:MachineState) where
  source:TicketSpatialSource x T base top a
  before:top≤B
  area:a.indices 191520=B
  limit:a.indices 191521=E
  stride:a.indices 191522=(T+1)*(n-d)
  fits:∀ h,h≤T → ∀j:Fin (n-d),descriptorAddress (a.indices (gramDirectoryPort side)) (n-d) h j.val+12≤top
  win:∀ h,h≤T → ∀j:Fin (n-d),FirstCellRank x h j → PublishedWindow p floor
    (descriptorAddress (a.indices (gramDirectoryPort side)) (n-d) h j.val) top x h j R a.memory
structure SchedulePrefix {n d p floor top base T B E:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a:MachineState}
    (bk:@CoarseScheduleBook n d p floor top base T B E side x R a)(h rank:ℕ)(g:MachineState):Prop where
  level:g.indices 190345=h
  row:g.indices 190521=rank
  count:g.indices 190522=n-d
  levels:g.indices 190524=T+1
  radix:g.registers 190368=(2:ℝ)^h
  front:g.indices 31=E
  ix:∀ k,scheduleRankIx k → k≠190345 → g.indices k=a.indices k
  reals:∀ k,scheduleRankRx k → k≠190368 → g.registers k=a.registers k
  frozen:∀ z,z<B → g.memory z=a.memory z
  tickets:∀ u (ul:u≤T) (i:Fin (n-d)) (first:FirstCellRank x u i),featureEarlier h rank u i.val →
    ∀ v,v<T+1-u → ∀ o:Fin (bk.win u ul i first).rows.length,
    PairTicket x (u+v) (bk.win u ul i first).rows[o.val]
      (pairScheduleBase B T (n-d) u i.val+2*(v*(bk.win u ul i first).rows.length+o.val)) g.memory
theorem schedule_pc {n d p floor top base T B E h row:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a g:MachineState}
    {bk:@CoarseScheduleBook n d p floor top base T B E side x R a}(v:SchedulePrefix bk h row g)(pc:ℕ):SchedulePrefix bk h row {g with pc:=pc}:=
    ⟨v.level,v.row,v.count,v.levels,v.radix,v.front,v.ix,v.reals,v.frozen,v.tickets⟩
theorem schedule_next_level {n d p floor top base T B E h:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a g:MachineState}
    {bk:@CoarseScheduleBook n d p floor top base T B E side x R a}(v:SchedulePrefix bk h (n-d) g):
    SchedulePrefix bk (h+1) 0 (spatialNextState g):=by
  obtain ⟨_,_,reset,level,radix,mem,ix,re⟩:=advance_spatial_level g
  refine ⟨level.trans (congrArg (·+1) v.level),reset,(ix _ (by decide)).trans v.count,(ix _ (by decide)).trans v.levels,
    by rw [radix,v.radix,pow_succ,mul_comm],(ix _ (by decide)).trans v.front,?_,?_,?_,?_⟩
  · intro k kept other
    apply Eq.trans _ (v.ix k kept other)
    apply ix
    have a:=kept.2.2.1
    have b:=kept.2.2.2
    simp <;>tauto
  · intro k kept other;exact (re k other).trans (v.reals k kept other)
  · intro z low;exact (congrFun mem z).trans (v.frozen z low)
  · intro u ul i first earlier w inside o
    rw [mem];apply v.tickets u ul i first _ w inside o
    unfold featureEarlier at earlier ⊢
    have limit:=i.isLt
    omega
end NLARootBatch.MomentGeometry
end
