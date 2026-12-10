module

public import SpectralRegularisation.Implementation.RootAssemblyQRPhysicalTraversalWork
public import SpectralRegularisation.Implementation.RootBatchReferenceQRGuardedStepArenaWork
public import SpectralRegularisation.Implementation.RootBatchReferenceQRLoaderArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyQRGuardedMatchedStepWork
public import SpectralRegularisation.Implementation.RootAssemblyQRColumnLoopCompilerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator InnerProduct BigOperators

theorem run_physical_qr_traversal_with_arena {n packed:ℕ} (x:Fin n→EuclideanSpace ℂ (Fin n))
    (w:Fin n→EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (level:Fin n→ℕ) (desc:Antitone level)
    (biorth:∀ i j,w i (x j)=if i=j then 1 else 0) (dual:∀ i,‖w i‖ ≤ ((2^(2^(level i)):ℕ):ℝ))
    (normalized:∀ i,‖x i‖ ≤ 2) (budget:∀ i,(2*n)^4 ≤ 2^(2^(level i)))
    (load:Program) (cost:Fin n→ℕ) (view:MachineState→Prop) (stable:ViewStable view packed)
    (loader:ActualQRLoaderWithArena load x level view packed cost) (s:MachineState) (pc:s.pc=0)
    (start:QRHead level view packed s (0:Matrix (Fin n) (Fin 0) ℂ) (0:Matrix (Fin 0) (Fin 0) ℂ)):
    ∃ (ticks:ℕ) (f:MachineState) (Q R:Matrix (Fin n) (Fin n) ℂ),
      execute (qrTraversal load) ticks s=some f ∧ Halted (qrTraversal load) f ∧
      ticks ≤ (∑ i,qrTraversalTariff level cost i)+1 ∧ QRPrefix le_rfl x (fun i=>2^(level i)) Q R ∧
      UnitColumns Q ∧ QRHead level view packed f Q R ∧ f.indices 31≤s.indices 31+n*(2*n*n+60*n+4):=by
  let Inv:ℕ→MachineState→Prop:=fun k a=>∃ (h:k ≤ n) (Q:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ),
    QRPrefix h x (fun i=>2^(level i)) Q R ∧ UnitColumns Q ∧ QRHead level view packed a Q R ∧ a.indices 31≤s.indices 31+k*(2*n*n+60*n+4)
  have ports k a (h:Inv k a):a.indices 178101=k ∧ a.indices 178100=n:=by
    obtain ⟨_,_,_,_,_,head,space⟩:=h;exact ⟨head.rank,head.dim⟩
  have step k a (next:k<n) (h:Inv k a) (p:a.pc=0):
      ∃ t f,execute (sequenceProgram load guardedMatchedQRStep) t a=some f ∧ Halted (sequenceProgram load guardedMatchedQRStep) f ∧
        Inv (k+1) {f with pc:=0} ∧ qrTraversalTotal level cost k+t+2 ≤ qrTraversalTotal level cost (k+1):=by
    let i:Fin n:=⟨k,next⟩
    obtain ⟨_,Q,R,cert,unit,head,space⟩:=h
    obtain ⟨t,g,read,done,pay,loadArea,loaded,bt,data,span,apart⟩:=loader i Q R a p head
    let z:MachineState:={g with pc:=0}
    have startG:=qr_head_pc stable loaded 0
    obtain ⟨u,f,B,T,go,halt,bill,stepArea,newCert,newDense,newUnit,prev,loc,dim,rank,qp,_,front,mem,idx⟩:=
      guarded_matched_qr_step_with_arena next x level w Q R z rfl i rfl bt data span apart cert biorth desc dual (normalized i) (budget i)
        startG.prior startG.place startG.above startG.dense unit startG.dim startG.rank
    have back:view f:=stable z f startG.source front mem idx
    have doneF:QRHead level view packed f B T:=⟨back,dim,rank,prev,loc,startG.above.trans_eq qp.symm,newDense⟩
    have reset:=qr_head_pc stable doneF 0
    have bounded:f.indices 31≤s.indices 31+(k+1)*(2*n*n+60*n+4):=by
      change f.indices 31≤g.indices 31+2*n*k+28*n+22*k+4 at stepArea
      have mul:=Nat.mul_le_mul_left (2*n) next.le
      rw [Nat.add_mul,one_mul];omega
    refine ⟨_,_,execute_sequence _ _ a g f t u read done go,halted_sequence _ _ _ halt,⟨next,B,T,newCert,newUnit,reset,bounded⟩,?_⟩
    unfold qrTraversalTotal
    rw [Finset.sum_range_succ,dif_pos next]
    unfold qrTraversalTariff
    change u ≤ 52000*(n+1)*(2^(level ⟨k,next⟩)+1)+70*n+30*k+552*2^(level ⟨k,next⟩)+454+traversalMaintenance level ⟨k,next⟩ at bill
    change t ≤ cost ⟨k,next⟩ at pay
    simp only [Fin.val_mk]
    omega
  have init:Inv 0 s:=⟨Nat.zero_le _,0,0,empty_qr_prefix _ _ _ _,fun _ j=>Fin.elim0 j,start,by simp⟩
  obtain ⟨t,f,run,halt,all,charge⟩:=run_column_loop _ n Inv (qrTraversalTotal level cost) ports step n 0 s (by omega) pc init
  obtain ⟨_,Q,R,cert,unit,head,area⟩:=all
  have endCost:qrTraversalTotal level cost n=∑ i,qrTraversalTariff level cost i:=by
    unfold qrTraversalTotal
    rw [Finset.sum_range];simp
  have zero:qrTraversalTotal level cost 0=0:=by simp [qrTraversalTotal]
  rw [zero,Nat.zero_add,endCost] at charge
  exact ⟨t,_,Q,R,run,halt,charge,cert,unit,qr_head_pc stable head _,area⟩
end NLARootMixedQR
end
