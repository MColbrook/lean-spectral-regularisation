module

public import SpectralRegularisation.Implementation.RootBatchReferenceBeginPairScheduleWork
public import SpectralRegularisation.Implementation.RootBatchReferenceTotalSchedulePriceWork
public import SpectralRegularisation.Implementation.RootBatchReferenceLevelRangeExistenceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
def originalPairSchedule(side:Bool):=sequenceProgram beginPairSchedule (fillCoarseSchedule side)
theorem original_pair_schedule {n d p floor top base T:ℕ}(side:Bool)(x:Fin (n-d)→ℂ)(R:ℕ→ℕ→ℂ)(a:MachineState)(pc:a.pc=0)
    (source:TicketSpatialSource x T base top a)(fits:∀h,h≤T → ∀i:Fin (n-d),
      descriptorAddress (a.indices (gramDirectoryPort side)) (n-d) h i.val+12≤top)
    (window:∀h,h≤T → ∀i:Fin (n-d),FirstCellRank x h i→PublishedWindow p floor
      (descriptorAddress (a.indices (gramDirectoryPort side)) (n-d) h i.val) top x h i R a.memory)
    (old:top≤a.indices 31)(rad:∀i,‖x i‖≤2):
    let k:=n-d
    let B:=a.indices 31
    let E:=pairScheduleEnd B T k
    ∃ t f,execute (originalPairSchedule side) t a=some f ∧ Halted (originalPairSchedule side) f ∧
      t≤(T+1)*((T+1)*(6561*k*(38*Nat.clog 2 (k+1)+133)+10*k)+k*(120+11*Nat.clog 2 (top+1)+11*Nat.clog 2 (k+1))+9)+19 ∧
      f.indices 31=E ∧ f.indices 191520=B ∧ f.indices 191521=E ∧ f.indices 191522=(T+1)*k ∧
      (∀ z,z<B→f.memory z=a.memory z) ∧ (∀ q,beginSI q → scheduleRankIx q → q≠190345 → f.indices q=a.indices q) ∧
      ∀h (hl:h≤T)(j:Fin k)(first:FirstCellRank x h j) v,v<T+1-h→∀o:Fin (window h hl j first).rows.length,
        PairTicket x (h+v) (window h hl j first).rows[o.val]
          (pairScheduleBase B T k h j.val+2*(v*(window h hl j first).rows.length+o.val)) f.memory:=by
  classical
  intro k B E
  obtain ⟨b,go,hb,area,limit,stride,front,level,rank,count,height,power,mem,ix,rr⟩:=begin_pair_schedule a pc
  let b0:MachineState:={b with pc:=0}
  have cap:b0.indices 31=E:=by simpa only [E,source.height,source.size] using front
  have idx(q:ℕ)(safe:beginSI q):b0.indices q=a.indices q:=ix q safe
  have src:TicketSpatialSource x T base top b0:=by
    apply source.transport
    · intro q safe
      have covers:∀l,l∈ticketSourcePorts→beginSI l:=by decide +kernel
      exact idx q (covers q safe)
    · intro z _;exact congrFun mem z
  have addr:b0.indices (gramDirectoryPort side)=a.indices (gramDirectoryPort side):=idx _ (by cases side <;>decide)
  have revised(h:ℕ)(hl:h≤T)(j:Fin k)(yes:FirstCellRank x h j):∃w:PublishedWindow p floor
      (descriptorAddress (b0.indices (gramDirectoryPort side)) k h j.val) top x h j R b0.memory,w.rows=(window h hl j yes).rows:=by
    let w:=window h hl j yes
    let w1:=cachedWindowCopy w (fits h hl j) (fun z _=>congrFun mem z)
    obtain ⟨w2,e,_⟩:=exact_window_stamp w1 (congrArg (fun ptr=>descriptorAddress ptr k h j.val) addr.symm)
    exact ⟨w2,e⟩
  let book:@CoarseScheduleBook n d p floor top base T B E side x R b0:=
    ⟨src,old,area,by simpa only [source.height,source.size] using limit,
      by simpa only [source.height,source.size] using stride,fun h hl j=>addr.symm ▸ fits h hl j,
      fun h hl j yes=>Classical.choose (revised h hl j yes)⟩
  have enough:B≤E:=Nat.le_add_right _ _
  obtain ⟨t,f,steps,stop,price,out,tickets⟩:=fill_coarse_schedule book enough rad level rank (count.trans source.size)
    (height.trans (congrArg (·+1) source.height)) power cap
  have ranges(h:ℕ)(hl:h≤T)(i:Fin k)(_:FirstCellRank x h i):∃l u,LocatedRange x h (sortedRankCell x h i) l u:=by
    let t:MachineState:={a with indices:=Function.update a.indices 190345 h,registers:=Function.update a.registers 190368 ((2:ℝ)^h)}
    have ready:SpatialLevelReady x h base t:=⟨by simpa [t] using source.size,by simp [t],by simpa [t] using source.stride,
      by simpa [t] using source.ptr,by simpa [t] using source.depth,by simpa [t] using source.leaves,by simp [t],
      by simpa [t] using (source.room h hl).trans old,source.levels h hl⟩
    exact level_range_exists ready rad (sortedRankCell x h i)
  have full:=total_coarse_schedule_price x (top:=top) ranges
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hb steps,halted_sequence _ _ _ stop,?_,out.front,
    (out.ix _ (by decide +kernel) (by decide)).trans book.area,(out.ix _ (by decide +kernel) (by decide)).trans book.limit,
    (out.ix _ (by decide +kernel) (by decide)).trans book.stride,fun z lo=>(out.frozen z lo).trans (congrFun mem z),
    fun z one two ne=>(out.ix z two ne).trans (idx z one),?_⟩
  · change 17+1+t≤_;dsimp only [k];omega
  · intro h hl j yes v lt o
    have e:(book.win h hl j yes).rows=(window h hl j yes).rows:=Classical.choose_spec (revised h hl j yes)
    let ord:Fin (book.win h hl j yes).rows.length:=⟨o.val,by rw [e];exact o.isLt⟩
    have hit:=tickets h hl j yes v lt ord
    simpa only [ord,e,k,relocateState] using hit
end NLARootBatch.MomentGeometry
end
