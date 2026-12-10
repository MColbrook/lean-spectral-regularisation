module

public import SpectralRegularisation.Implementation.RootAssemblyQRMatchedPhysicalStepWork
public import SpectralRegularisation.Implementation.RootBatchReferenceQRCommittedStepArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyQRComputeCommittedMatchedWork
public import SpectralRegularisation.Implementation.RootBatchQRAppendCommittedColumnWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator InnerProduct

theorem matched_physical_qr_step_with_arena {n k packed:ℕ} (next:k<n) (x:Fin n→EuclideanSpace ℂ (Fin n)) (b:Fin n→ℕ)
    (w:Fin n→EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ)
    (a:MachineState) (pc:a.pc=0) (bits:a.indices 178103=b ⟨k,next⟩) (input:qrWords a (a.indices 178120) n=x ⟨k,next⟩)
    (span:a.indices 178120+2*n≤a.indices 31) (old:QRPrefix next.le x b A R)
    (biorth:∀ i l,w i (x l)=if i=l then 1 else 0) (ordered:∀ i j:Fin n,i<j → b j≤b i)
    (dual_bound:∀ i,‖w i‖≤((2^(b i):ℕ):ℝ)) (normalized:‖x ⟨k,next⟩‖≤2)
    (bank:MatchedQRBank a (b ⟨k,next⟩) A) (place:QRPlanePlacement a n packed) (before:packed+8*n≤a.indices 178110)
    (dense:DenseFactors A R a) (units:UnitColumns A) (dim:a.indices 178100=n) (rank:a.indices 178101=k):
    ∃ (t:ℕ) (f:MachineState) (B:Matrix (Fin n) (Fin (k+1)) ℂ) (T:Matrix (Fin (k+1)) (Fin (k+1)) ℂ),
      execute matchedPhysicalQRStep t a=some f ∧ Halted matchedPhysicalQRStep f ∧
      t≤52000*(n+1)*(b ⟨k,next⟩+1)+70*n+30*k+552*b ⟨k,next⟩+453+qrReplayCost n (b ⟨k,next⟩) ∧ f.indices 31=a.indices 31+28*n+22*k+4 ∧
      QRPrefix next x b B T ∧ DenseFactors B T f ∧ UnitColumns B ∧
      MatchedQRBank f (b ⟨k,next⟩) B ∧ QRPlanePlacement f n packed ∧
      (∀ i:Fin n,∀ l:Fin k,B i l.castSucc=A i l) ∧ (∀ i l:Fin k,T i.castSucc l.castSucc=R i l) ∧
      f.indices 178100=n ∧ f.indices 178101=k+1 ∧ f.indices 178103=b ⟨k,next⟩ ∧
      f.indices 178110=a.indices 178110 ∧ f.indices 178111=a.indices 178111 ∧ a.indices 31≤f.indices 31 ∧
      (∀ addr:ℕ,addr<a.indices 178110 → (addr<packed ∨ packed+8*n≤addr) → f.memory addr=a.memory addr):=by
  obtain ⟨t,g,B,T,run,halt,time,area,cert,stored,unit,tables,loc,keep,keepR,gRank,gQ,gR,front,gMem,high⟩:=
    compute_committed_matched_with_arena next x b w A R a pc bits input span old biorth ordered dual_bound normalized bank place before dense units dim rank
  let z:MachineState:={g with pc:=0}
  have order:packed+8*n≤g.indices 178110:=before.trans_eq gQ.symm
  have lift:=matched_bank_after_dense (f:=z) tables loc order le_rfl (fun _ _ _ _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
  have zd:DenseFactors B T z:=⟨stored.size,stored.separate,stored.live,stored.columns,stored.triangular,stored.lower⟩
  obtain ⟨u,f,add,done,cost,newBank,finalDense,finalPlace,newTop,fMem,fQ,fR,fBits,_⟩:=
    append_committed_q_column z rfl lift.1 zd unit keep lift.2 order
  let out:=relocateState computeDenseQRColumn.length f
  have order':packed+8*n≤f.indices 178110:=order.trans_eq fQ.symm
  have lifted:=matched_bank_after_dense (f:=out) newBank finalPlace order' le_rfl (fun _ _ _ _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
  have ports:f.indices 178100=n ∧ f.indices 178101=k+1:=by obtain ⟨_,ready,_,_⟩:=newBank;exact ⟨(ready false).dim,(ready false).rank⟩
  refine ⟨_,out,B,T,execute_sequence _ _ a g f t u run halt add,halted_sequence _ _ _ done,by omega,show f.indices 31=_ by change f.indices 31=g.indices 31+2*n at newTop;rw [newTop,area];ring,cert,
    ⟨finalDense.size,finalDense.separate,finalDense.live,finalDense.columns,finalDense.triangular,finalDense.lower⟩,unit,lifted.1,lifted.2,keep,keepR,
    ports.1,ports.2,fBits.trans ((high _ (by decide) (by decide) (by decide) (by decide)).trans bits),fQ.trans gQ,fR.trans gR,?_,?_⟩
  · change a.indices 31≤f.indices 31
    change f.indices 31=g.indices 31+2*n at newTop
    omega
  · intro addr low outside
    have oldSep:=dense.separate
    have oldLive:=dense.live
    exact (fMem addr (by change addr<g.indices 31;omega) outside).trans (gMem addr low)
end NLARootMixedQR
end
