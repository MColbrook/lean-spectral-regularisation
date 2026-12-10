module

public import SpectralRegularisation.Implementation.RootBatchWidenCompleteGramTargetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentEmbed
open DeterministicSpectralRegularisation NLALocalIterationMixedMomentLoopCode
local instance(k:ℕ):Decidable (rowKeeps k):=by unfold rowKeeps;infer_instance
local instance(c k:ℕ):Decidable (sweepRegs c k):=by unfold sweepRegs;infer_instance
def bankKeeps (k:ℕ):Prop:=sweepRegs 187517 k ∧ k≠187516
local instance(k:ℕ):Decidable (bankKeeps k):=by unfold bankKeeps;infer_instance
def gramAllTargets:=code 187516 187515 187518 gramOneTarget
theorem widen_gram_array (a:MachineState)(pc:a.pc=0)(n m:ℕ)(width:a.indices 187500=m)(bound:a.indices 187515=n)
    (start:a.indices 187516=0)(unit:a.indices 187518=1)(src:a.indices 187511+2*(n*(m*m))≤a.indices 187514)
    (head:a.indices 187512+n≤a.indices 187514):
    let w:=m+1
    let W:=w*w
    let B:=a.indices 187514
    let V:=packedValue W (fun i=>packedValue w (expandedGram a.memory (a.indices 187511) (a.indices 187512) m i))
    ∃ t f,execute gramAllTargets t a=some f ∧ Halted gramAllTargets f ∧ t≤n*(gramTargetPrice m+2)+1 ∧
      RowFrame bankKeeps realKeeps a f ∧ WordBlock a.memory f.memory B (n*W) V:=by
  intro w W B V
  apply consecutive_rows gramOneTarget 187516 187515 187518 n W (gramTargetPrice m) B V bankKeeps realKeeps
    (by intro k;exact k.2 rfl) (by decide) (by decide) a pc start bound unit
  intro i b hi cur frame prev
  have wid:b.indices 187500=m:=(frame.ix _ (by decide)).trans width
  have g:b.indices 187511=a.indices 187511:=frame.ix _ (by decide)
  have h:b.indices 187512=a.indices 187512:=frame.ix _ (by decide)
  have d:b.indices 187514=B:=frame.ix _ (by decide)
  let c:={b with pc:=0}
  obtain ⟨t,f,go,hh,time,keep,words⟩:=widen_gram_target c rfl n m i wid cur hi ((frame.ix _ (by decide)).trans unit)
    (by change b.indices 187511+2*(n*(m*m))≤b.indices 187514;rw [g,d];exact src)
  have add:gramTargetBase (c.indices 187514) m i=B+2*(i*W):=by change b.indices 187514+2*(i*W)=_;rw [d]
  rw [add] at words
  refine ⟨_,_,go,hh,time,(keep.ix _ (by decide)).trans cur,
    ⟨fun k hk=>keep.ix k hk.1,keep.re⟩,words.changeValues ?_⟩
  intro q ql
  change _=packedValue W _ (i*W+q)
  rw [packed_at _ _ _ ql]
  change expandedGram b.memory (b.indices 187511) (b.indices 187512) m i (q/w) (q%w)=expandedGram a.memory (a.indices 187511) (a.indices 187512) m i (q/w) (q%w)
  rw [g,h]
  have row:q/w<w:=(Nat.div_lt_iff_lt_mul (by dsimp [w];omega)).mpr ql
  have col:q%w<w:=Nat.mod_lt _ (by dsimp [w];omega)
  generalize rr:q/w=r at row ⊢
  generalize cc:q%w=j at col ⊢
  cases r with
  | zero=>
    cases j with
    | zero => change ((b.memory (a.indices 187512+i):ℝ):ℂ)=_;rw [prev.away _ (Or.inl (by dsimp [B];omega))];rfl
    | succ j => rfl
  | succ r=>
    cases j with
    | zero => rfl
    | succ j =>
      have rlt:r<m:=by dsimp [w] at row;omega
      have jlt:j<m:=by dsimp [w] at col;omega
      have h0:i*m+r<n*m:=by have:=last_row_within (m:=m) hi;omega
      have h1:=last_row_within (m:=m) h0
      rw [Nat.mul_assoc] at h1
      apply read_before (fun x hx=>prev.away x (Or.inl hx))
      dsimp [B];omega
end NLARootBatch.MomentEmbed
end
