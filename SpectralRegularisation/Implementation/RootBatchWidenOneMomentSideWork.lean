module

public import SpectralRegularisation.Implementation.RootBatchWidenConfiguredTablesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentEmbed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
local instance(k:ℕ):Decidable (rowKeeps k):=by unfold rowKeeps;infer_instance
local instance(c k:ℕ):Decidable (sweepRegs c k):=by unfold sweepRegs;infer_instance
local instance(k:ℕ):Decidable (bankKeeps k):=by unfold bankKeeps;infer_instance
def finishSide:List Assignment:=[.literal 4 0,.add 31 187519 4]
def oneSide (side:Bool):=sequenceProgram (program (sideArgs side)) (sequenceProgram configuredTables (program finishSide))
def sideKeeps (side:Bool)(k:ℕ):Prop:=bankKeeps k ∧ k∉(sideArgs side).map destination
structure TailSpans (side:Bool)(n m:ℕ)(a:MachineState):Prop where
  coeff:a.indices (187530+planeOffset side)+2*(n*m)≤a.indices 31
  gram:a.indices (187531+planeOffset side)+2*(n*(m*m))≤a.indices 31
  head:a.indices (headPort side)+n≤a.indices 31
theorem one_side (side:Bool)(n m:ℕ)(a:MachineState)(pc:a.pc=0)(size:a.indices 187515=n)(width:a.indices 187500=m)
    (source:TailSpans side n m a):
    let B:=a.indices 31
    let G:=expandedGBase B n m
    let U:=expandedEnd B n m
    ∃t f,execute (oneSide side) t a=some f ∧ Halted (oneSide side) f ∧ t≤configuredPrice n m+21 ∧
      f.indices (187536+planeOffset side)=B ∧ f.indices (187537+planeOffset side)=G ∧ f.indices 31=U ∧
      (∀ x,x<B ∨ U≤x → f.memory x=a.memory x) ∧ RowFrame (sideKeeps side) realKeeps a f ∧
      EmbeddedTables n m (a.indices (187530+planeOffset side)) (a.indices (187531+planeOffset side)) (a.indices (headPort side)) B G a.memory f.memory:=by
  intro B G U
  obtain ⟨pre,stop,lay,mem,real,reg⟩:=allocate_widened_side side n m a pc size width
  let c:={run (sideArgs side) a with pc:=0}
  have wi:c.indices 187500=m:=(reg _ (by cases side <;> decide)).trans width
  have sz:c.indices 187515=n:=(reg _ (by cases side <;> decide)).trans size
  obtain ⟨u,b,runC,hh,time,frame,away,table⟩:=configured_tables c rfl n m wi sz lay.zero lay.one
    (by change (run (sideArgs side) a).indices 187510+_≤_;rw [lay.coeff,lay.outC];exact source.coeff)
    (by change (run (sideArgs side) a).indices 187511+_≤_;rw [lay.gram,lay.outC];exact source.gram)
    (by change (run (sideArgs side) a).indices 187512+_≤_;rw [lay.head,lay.outC];exact source.head)
    (by change (run (sideArgs side) a).indices 187513+_≤_;rw [lay.outC,lay.outG];rfl)
  let d:={b with pc:=0}
  let f:=run finishSide d
  obtain ⟨ex,done,_⟩:=program_correct finishSide d rfl
  have ptr(k:ℕ)(lo:34≤k):f.indices k=b.indices k:=by simp [f,d,finishSide,run,applyAssignment,destination,value,
    Function.update_of_ne (show k≠4 by omega),Function.update_of_ne (show k≠31 by omega)]
  have finish:f.indices 31=U:=by
    change (run finishSide d).indices 31=_
    simp [finishSide,run,applyAssignment,destination,value]
    exact (frame.ix _ (by decide)).trans lay.endAt
  have fm:f.memory=b.memory:=run_memory _ _
  have fr:f.registers=b.registers:=run_reals _ _
  have cm:c.memory=a.memory:=mem
  change EmbeddedTables n m ((run (sideArgs side) a).indices 187510) ((run (sideArgs side) a).indices 187511)
    ((run (sideArgs side) a).indices 187512) ((run (sideArgs side) a).indices 187513) ((run (sideArgs side) a).indices 187514) c.memory b.memory at table
  rw [lay.coeff,lay.gram,lay.head,lay.outC,lay.outG,cm] at table
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ pre stop (execute_sequence _ _ _ _ _ _ _ runC hh ex),halted_sequence _ _ _ (halted_sequence _ _ _ done),
    ?_,(ptr _ (by cases side <;> decide)).trans ((frame.ix _ (by cases side <;> decide)).trans lay.savedC),
    (ptr _ (by cases side <;> decide)).trans ((frame.ix _ (by cases side <;> decide)).trans lay.savedG),finish,?_,⟨?_,?_⟩,?_⟩
  · change 17+1+(u+1+2)≤_;omega
  · intro x hx;change f.memory x=a.memory x
    apply (congrFun fm x).trans
    apply (away x (by change x<(run (sideArgs side) a).indices 187513 ∨ _;rw [lay.outC];change x<a.indices 31 ∨ (run (sideArgs side) a).indices 187514+_≤_;rw [lay.outG];exact hx)).trans
    exact congrFun cm x
  · intro k hk;exact (ptr k hk.1.1.1.1).trans ((frame.ix k hk.1).trans (reg k hk.2))
  · intro k hk;exact (congrFun fr k).trans ((frame.re k hk).trans (congrFun real k))
  · change EmbeddedTables _ _ _ _ _ _ _ _ f.memory;rw [fm];exact table
end NLARootBatch.MomentEmbed
end
