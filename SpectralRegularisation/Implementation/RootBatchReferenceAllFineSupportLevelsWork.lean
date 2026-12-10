module

public import SpectralRegularisation.Implementation.RootBatchReferenceVisitPairLevelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed

theorem all_fine_support_levels {n lo T B:ℕ} {x:Fin n→ℂ} {rows:List (Fin n)} (a:MachineState)
    (data:PairLevelFamily x rows lo T B a) (rad:∀ i,‖x i‖≤2)
    (zero:a.indices 190575=0) (first:a.indices 191510=0) (total:a.indices 191511=T+1-lo):
    let H:=T+1-lo
    ∃ t f,execute fineLevelSweep t {a with pc:=0}=some f ∧ Halted fineLevelSweep f ∧
      t≤H*(rows.length*(38*Nat.clog 2 (n+1)+133)+10)+1 ∧
      f.indices 31=a.indices 31+2*(H*rows.length) ∧
      (∀ j,j<H → ∀ o:Fin rows.length,PairTicket x (lo+j) rows[o.val] (a.indices 31+2*(j*rows.length+o.val)) f.memory) ∧
      (∀ z,z<a.indices 31 ∨ a.indices 31+2*(H*rows.length)≤z → f.memory z=a.memory z) ∧
      (∀ q,pairLevelIKept q → f.indices q=a.indices q) ∧ ∀ q,pairLevelRKept q → f.registers q=a.registers q:=by
  intro H
  let I:=PairLevelPrefix x rows lo T a
  have init:I 0 a:=⟨first,total,zero,by simpa using data.inputs.ready.level,by simpa using data.inputs.ready.radix,
    by simp,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,by intro i impossible;omega⟩
  let C:=rows.length*(38*Nat.clog 2 (n+1)+133)+8
  have step(j:ℕ)(g:MachineState)(inside:j<H)(now:I j g)(_at:g.indices 191510=j)(_cap:g.indices 191511=H):
      ∃ t f,execute fineLevelBody t {g with pc:=0}=some f ∧ Halted fineLevelBody f ∧ t≤C ∧ I (j+1) f ∧
      f.indices 191510=j+1 ∧ f.indices 191511=H:=by
    obtain ⟨t,f,go,hf,cost,more⟩:=visit_pair_level data now rad inside
    exact ⟨t,f,go,hf,cost,more,more.offset,more.height⟩
  obtain ⟨t,f,go,hf,time,done,_,_⟩:=scan_by_local_price 191510 191511 H fineLevelBody I (fun _=>C) step a init first total
  exact ⟨t,_,go,hf,by simpa [C] using time,done.frontier,done.tickets,done.frame,done.ix,done.reals⟩
end NLARootBatch.MomentGeometry
end
