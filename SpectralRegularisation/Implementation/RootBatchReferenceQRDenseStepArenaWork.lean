module

public import SpectralRegularisation.Implementation.RootAssemblyQRExecutedDenseFrameWork
public import SpectralRegularisation.Implementation.RootBatchReferenceQRNormalizedPrefixArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyQRExecutedDensePrefixWork
public import SpectralRegularisation.Implementation.RootAssemblyQRExecutedPrefixAllocationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed
open scoped Matrix.Norms.L2Operator InnerProduct

theorem execute_dense_qr_frame_with_arena {n k:ℕ} (next:k<n) (x:Fin n→EuclideanSpace ℂ (Fin n)) (b:Fin n→ℕ)
    (w:Fin n→EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ)
    (a:MachineState) (pc:a.pc=0) (bits:a.indices 178103=b ⟨k,next⟩) (input:qrWords a (a.indices 178120) n=x ⟨k,next⟩)
    (span:a.indices 178120+2*n≤a.indices 31) (old:QRPrefix next.le x b A R)
    (biorth:∀ i l,w i (x l)=if i=l then 1 else 0) (ordered:∀ i j:Fin n,i<j → b j≤b i)
    (dual_bound:∀ i,‖w i‖≤((2^(b i):ℕ):ℝ)) (normalized:‖x ⟨k,next⟩‖≤2)
    (pr ad:Bool→ℕ→ℕ→ℝ) (prExact:∀ i l,groupEntry pr i.val l.val=A i l)
    (adExact:∀ i l,groupEntry ad i.val l.val=Aᴴ i l)
    (prStored:QRTableSource a false n k (b ⟨k,next⟩) pr) (adStored:QRTableSource a true n k (b ⟨k,next⟩) ad)
    (dense:DenseFactors A R a) (dim:a.indices 178100=n) (rank:a.indices 178101=k):
    ∃ (t:ℕ) (f:MachineState) (B:Matrix (Fin n) (Fin (k+1)) ℂ) (T:Matrix (Fin (k+1)) (Fin (k+1)) ℂ),
      execute computeDenseQRColumn t a=some f ∧ Halted computeDenseQRColumn f ∧
      t≤52000*(n+1)*(b ⟨k,next⟩+1)+70*n+30*k+552*b ⟨k,next⟩+452 ∧ f.indices 31=a.indices 31+26*n+22*k+4 ∧
      QRPrefix next x b B T ∧ DenseFactors B T f ∧ (∀ i:Fin n,‖B i (Fin.last k)‖≤1) ∧
      (∀ i:Fin n,∀ l:Fin k,B i l.castSucc=A i l) ∧ (∀ i l:Fin k,T i.castSucc l.castSucc=R i l) ∧
      f.indices 178110=a.indices 178110 ∧ f.indices 178111=a.indices 178111 ∧
      a.indices 31≤f.indices 31 ∧ (∀ (i : ℕ), 178100 ≤ i → f.registers i=a.registers i) ∧
      (∀ addr:ℕ,addr<a.indices 178110 → f.memory addr=a.memory addr) ∧
      (∀ (i : ℕ), 178100 ≤ i → i<178150 → i≠178120 → i≠178121 → f.indices i=a.indices i):=by
  obtain ⟨t,g,B,T,run,halt,price,area,cert,qw,rwds,_,unit,qprev,rprev,qbound,rbound,frame⟩:=execute_allocated_qr_prefix_with_arena next x b w A R a pc
    bits input span old biorth ordered dual_bound normalized pr ad prExact adExact prStored adStored
  let z:MachineState:={g with pc:=0}
  have transported:=dense_factors_transport dense frame
  have dg:DenseFactors A R z:=⟨transported.size,transported.separate,transported.live,transported.columns,transported.triangular,transported.lower⟩
  have same (i:ℕ) (lo : 178100 ≤ i) (hi : i < 178150) (ne₀:i≠178120) (ne₁:i≠178121):z.indices i=a.indices i:=frame.indices i lo hi ne₀ ne₁
  have room:z.indices 178111+denseSize n≤z.indices 107:=by
    change g.indices 178111+denseSize n≤g.indices 107
    rw [frame.indices 178111 (by decide) (by decide) (by decide) (by decide)]
    exact dense.live.trans qbound
  obtain ⟨u,f,cp,ch,cprice,cop⟩:=copy_both_factors next z rfl ((same _ (by decide) (by decide) (by decide) (by decide)).trans dim)
    ((same _ (by decide) (by decide) (by decide) (by decide)).trans rank) dg.separate room rbound
  have stored:DenseFactors B T f:=advance_dense_factors next dg cop cert.upper qw rwds qprev rprev
  refine ⟨_,_,B,T,execute_sequence _ _ a g f t u run halt cp,halted_sequence _ _ _ ch,by omega,show f.indices 31=_ by exact cop.frontier.trans area,cert,
    ⟨stored.size,stored.separate,stored.live,stored.columns,stored.triangular,stored.lower⟩,unit,qprev,rprev,
    (cop.high _ (by decide)).trans (same _ (by decide) (by decide) (by decide) (by decide)),
    (cop.high _ (by decide)).trans (same _ (by decide) (by decide) (by decide) (by decide)),
    frame.frontier.trans_eq cop.frontier.symm,fun i hi=>(cop.reals i (by omega)).trans (frame.reals i hi),?_,?_⟩
  · intro addr below
    have qp:=same 178110 (by decide) (by decide) (by decide) (by decide)
    have rp:=same 178111 (by decide) (by decide) (by decide) (by decide)
    have sep:=dense.separate
    have mem:=dense.live
    apply Eq.trans (cop.outside addr (Or.inl ?_) (Or.inl ?_)) (frame.oldmem addr (by omega))
    · unfold denseStart;omega
    · unfold denseStart;omega
  · intro i lo hi ne₀ ne₁
    exact (cop.high _ (by omega)).trans (same _ lo hi ne₀ ne₁)
end NLARootMixedQR
end
