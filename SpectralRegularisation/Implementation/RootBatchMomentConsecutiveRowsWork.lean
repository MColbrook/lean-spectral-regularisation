module

public import SpectralRegularisation.Implementation.RootBatchMomentRowsCountedWork
public import SpectralRegularisation.Implementation.RootBatchWidenWordBlocksWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentEmbed
open DeterministicSpectralRegularisation NLALocalIterationMixedMomentLoopCode NLABalancedRecoveryStageSequence
structure RowFrame (P R:ℕ→Prop)(a b:MachineState):Prop where
  ix:∀k,P k → b.indices k=a.indices k
  re:∀k,R k → b.registers k=a.registers k
theorem consecutive_rows (body:Program)(cursor bound one n w price B:ℕ)(V:ℕ→ℂ)
    (P R:ℕ→Prop)(notcur:¬P cursor)(keepB:P bound)(keepU:P one)
    (a:MachineState)(pc:a.pc=0)(start:a.indices cursor=0)(size:a.indices bound=n)(unit:a.indices one=1)
    (step:∀ j (b:MachineState),j<n → b.indices cursor=j → RowFrame P R a b →
      WordBlock a.memory b.memory B (j*w) V →
      ∃ t f,execute body t {b with pc:=0}=some f ∧ Halted body f ∧ t≤price ∧
        f.indices cursor=j ∧ RowFrame P R b f ∧
        WordBlock b.memory f.memory (B+2*(j*w)) w (fun k=>V (j*w+k))):
    ∃ t f,execute (code cursor bound one body) t a=some f ∧ Halted (code cursor bound one body) f ∧
      t≤n*(price+2)+1 ∧ RowFrame P R a f ∧ WordBlock a.memory f.memory B (n*w) V:=by
  let I:=fun j (b:MachineState)=>RowFrame P R a b ∧ WordBlock a.memory b.memory B (j*w) V
  have init:I 0 a:=⟨⟨fun _ _=>rfl,fun _ _=>rfl⟩,by simpa using block_zero a.memory B V⟩
  have next (j:ℕ)(b:MachineState)(lt:j<n)(_:b.pc=0)(cur:b.indices cursor=j)(_:b.indices bound=n)(_:b.indices one=1)(H:I j b):
      ∃ t f,execute body t {b with pc:=0}=some f ∧ Halted body f ∧ t≤price ∧ f.indices cursor=j ∧
        f.indices bound=n ∧ f.indices one=1 ∧ I (j+1) (countedLoopBump (relocateState 1 f) cursor one 0):=by
    obtain ⟨t,f,go,done,time,index,frame,words⟩:=step j b lt cur H.1 H.2
    refine ⟨_,_,go,done,time,index,(frame.ix _ keepB).trans ((H.1.ix _ keepB).trans size),
      (frame.ix _ keepU).trans ((H.1.ix _ keepU).trans unit),⟨⟨?_,?_⟩,?_⟩⟩
    · intro k hk;have ne:k≠cursor:=by rintro rfl;exact notcur hk
      simpa [countedLoopBump,relocateState,Function.update_of_ne ne] using (frame.ix k hk).trans (H.1.ix k hk)
    · intro k hk;exact (frame.re k hk).trans (H.1.re k hk)
    · change WordBlock a.memory f.memory B ((j+1)*w) V
      simpa only [Nat.add_mul,one_mul] using H.2.append words
  obtain ⟨t,f,ex,hh,bill,output⟩:=counted_rows body cursor bound one n price (by rintro rfl;exact notcur keepB)
    (by rintro rfl;exact notcur keepU) I a pc start size unit init next
    (fun j b pos h=>⟨⟨h.1.ix,h.1.re⟩,h.2⟩)
  exact ⟨_,_,ex,hh,bill,output⟩
end NLARootBatch.MomentEmbed
end
