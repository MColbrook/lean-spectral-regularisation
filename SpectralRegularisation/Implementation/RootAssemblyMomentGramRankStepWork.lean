module

public import SpectralRegularisation.Implementation.RootAssemblyMomentPrepareSpatialRankWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentConditionalGramWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.Packed NLANaturalIndexCode NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator
def bumpRank:List Assignment:=[.literal 190529 1,.add 190521 190521 190529]
def gramRankStep (side:Bool):=sequenceProgram (sequenceProgram prepareSpatialRank (conditionalGram side)) (program bumpRank)

theorem run_gram_rank (side:Bool){n d p floor h start:ℕ}(x:Fin (n-d)→ℂ)(j:Fin (n-d))(a:MachineState)(pc:a.pc=0)
    (norm:∀i,‖x i‖≤2)(ready:SpatialLevelReady x h start a)(rank:a.indices 190521=j.val)
    (R:ℕ→ℕ→ℂ)(bank:IntegerGramBank n d p R (a.indices (mantissaPort side)) a)
    (stride:a.indices 187462=n-d)(n2:2≤n)(bits:a.indices 187463=momentPackingBits n p)
    (shift:a.registers 187465=(groupMantissa (momentPackingBits n p):ℝ))(radix:a.registers 187466=((2^(26*momentPackingBits n p):ℕ):ℝ))
    (slot:recordOf side a+12≤floor)(arena:floor≤a.indices 31):
    ∃t f,execute (gramRankStep side) t a=some f ∧ Halted (gramRankStep side) f ∧
      t≤40+conditionalClock (momentPackingBits n p) x h j ∧
      (FirstCellRank x h j → Nonempty (PublishedWindow p floor (recordOf side a) (f.indices 31) x h j R f.memory)) ∧
      f.indices 31=a.indices 31+conditionalSpace x h j ∧
      (∀z,z<a.indices 31 → z<recordOf side a ∨ recordOf side a+12≤z → f.memory z=a.memory z) ∧
      f.indices 190521=j.val+1 ∧ (∀i∈sweepInts,f.indices i=a.indices i) ∧ ∀i∈sweepReals,f.registers i=a.registers i:=by
  obtain ⟨u,z,prep,hp,pu,mem,wr,flag,binary,zero,ix,re⟩:=prepare_spatial_rank x h start j a pc ready rank
  let z0:MachineState:={z with pc:=0}
  have ptr:z0.indices (mantissaPort side)=a.indices (mantissaPort side):=by cases side <;>exact ix _ (by decide)
  have same:z0.indices 31=a.indices 31:=ix _ (by decide)
  have stored:IntegerGramBank n d p R (z0.indices (mantissaPort side)) z0:=by
    rw [ptr];exact bank.copy same.ge (fun k _=>congrFun mem k)
  have record:recordOf side z0=recordOf side a:=by
    unfold recordOf;rw [show z0.indices (gramDirectoryPort side)=a.indices (gramDirectoryPort side) by cases side <;>exact ix _ (by decide),
      show z0.indices 190522=a.indices 190522 from ix _ (by decide),show z0.indices 190345=a.indices 190345 from ix _ (by decide),
      show z0.indices 190521=a.indices 190521 from ix _ (by decide)]
  have ready0:WindowReady x h start (sortedRankCell x h j) z0:=⟨wr.dimension,wr.level,wr.stride,wr.startAddr,wr.depth,wr.leaves,wr.radix,wr.cx,wr.cy,wr.room,wr.stored⟩
  obtain ⟨v,g,body,hg,cu,out,top,old,num,gix,gre⟩:=run_conditional_gram side x j z0 rfl norm ready0 flag binary zero
    ((ix 190521 (by decide)).trans rank) R stored ((ix 187462 (by decide)).trans stride) n2
    ((ix 187463 (by decide)).trans bits) ((re 187465 (by decide)).trans shift) ((re 187466 (by decide)).trans radix)
    (record.symm ▸ slot) (same.symm ▸ arena)
  let c:=relocateState prepareSpatialRank.length g
  let c0:MachineState:={c with pc:=0}
  let y:=run bumpRank c0
  let f:=relocateState (sequenceProgram prepareSpatialRank (conditionalGram side)).length y
  have joined:=execute_sequence _ _ _ _ _ _ _ prep hp body
  have hj:Halted (sequenceProgram prepareSpatialRank (conditionalGram side)) c:=halted_sequence _ _ _ hg
  obtain ⟨inc,hh,_⟩:=program_correct bumpRank c0 rfl
  have ki (i:ℕ)(safe:i≠190521)(safe2:i≠190529):f.indices i=g.indices i:=by
    change (run bumpRank c0).indices i=c0.indices i;simp [bumpRank,run,applyAssignment,destination,value,Function.update_apply,safe,safe2]
  have price:u+1+v+1+2≤40+conditionalClock (momentPackingBits n p) x h j:=by omega
  refine ⟨_,f,execute_sequence _ _ _ _ _ _ _ joined hj inc,halted_sequence _ _ _ hh,price,?_,?_,?_,?_,?_,?_⟩
  · intro first;rw [←record,ki 31 (by decide) (by decide)];change Nonempty (PublishedWindow _ _ _ _ _ _ _ _ (run bumpRank c0).memory)
    rw [run_memory];exact out first
  · rw [ki 31 (by decide) (by decide),top,same]
  · intro i small away;change (run bumpRank c0).memory i=a.memory i
    rw [run_memory];exact (old i (same.symm ▸ small) (record.symm ▸ away)).trans (congrFun mem i)
  · change (run bumpRank c0).indices 190521=_;simp [bumpRank,run,applyAssignment,destination,value,c0,c,relocateState,num]
  · intro i hi
    have facts:∀ i∈sweepInts,i≠190521 ∧ i≠190529 ∧ i∉rankIndexChanges:=by decide +kernel
    obtain ⟨a1,a2,a3⟩:=facts i hi;exact (ki i a1 a2).trans ((gix _ hi).trans (ix i a3))
  · intro i hi
    have facts:∀ i∈sweepReals,i∉rankRealChanges:=by decide +kernel
    exact (congrFun (run_reals bumpRank c0) i).trans ((gre _ hi).trans (re _ (facts _ hi)))
end NLARootBatch.MomentConstruction
end
