module

public import SpectralRegularisation.Implementation.RootAssemblyQRComputeCommittedMatchedWork
public import SpectralRegularisation.Implementation.RootBatchReferenceQRDenseStepArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyQRExecutedDenseFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyQRMatchedBankDenseFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyQRDenseUnitColumnsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed
open scoped Matrix.Norms.L2Operator InnerProduct

theorem compute_committed_matched_with_arena {n k packed:ℕ} (next:k<n) (x:Fin n→EuclideanSpace ℂ (Fin n)) (b:Fin n→ℕ)
    (w:Fin n→EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ)
    (a:MachineState) (pc:a.pc=0) (bits:a.indices 178103=b ⟨k,next⟩) (input:qrWords a (a.indices 178120) n=x ⟨k,next⟩)
    (span:a.indices 178120+2*n≤a.indices 31) (old:QRPrefix next.le x b A R)
    (biorth:∀ i l,w i (x l)=if i=l then 1 else 0) (ordered:∀ i j:Fin n,i<j → b j≤b i)
    (dual_bound:∀ i,‖w i‖≤((2^(b i):ℕ):ℝ)) (normalized:‖x ⟨k,next⟩‖≤2)
    (bank:MatchedQRBank a (b ⟨k,next⟩) A) (place:QRPlanePlacement a n packed) (before:packed+8*n≤a.indices 178110)
    (dense:DenseFactors A R a) (units:UnitColumns A) (dim:a.indices 178100=n) (rank:a.indices 178101=k):
    ∃ (t:ℕ) (f:MachineState) (B:Matrix (Fin n) (Fin (k+1)) ℂ) (T:Matrix (Fin (k+1)) (Fin (k+1)) ℂ),
      execute computeDenseQRColumn t a=some f ∧ Halted computeDenseQRColumn f ∧
      t≤52000*(n+1)*(b ⟨k,next⟩+1)+70*n+30*k+552*b ⟨k,next⟩+452 ∧ f.indices 31=a.indices 31+26*n+22*k+4 ∧
      QRPrefix next x b B T ∧ DenseFactors B T f ∧ UnitColumns B ∧
      MatchedQRBank f (b ⟨k,next⟩) A ∧ QRPlanePlacement f n packed ∧
      (∀ i:Fin n,∀ l:Fin k,B i l.castSucc=A i l) ∧ (∀ i l:Fin k,T i.castSucc l.castSucc=R i l) ∧
      f.indices 178101=k ∧ f.indices 178110=a.indices 178110 ∧ f.indices 178111=a.indices 178111 ∧
      a.indices 31≤f.indices 31 ∧ (∀ addr:ℕ,addr<a.indices 178110 → f.memory addr=a.memory addr) ∧
      (∀ (i : ℕ), 178100 ≤ i → i<178150 → i≠178120 → i≠178121 → f.indices i=a.indices i):=by
  obtain ⟨mat,tab,pt,atbl⟩:=bank
  obtain ⟨t,f,B,T,run,halt,price,area,cert,physical,unit,keep,keepR,qp,rp,front,hr,hm,hi⟩:=execute_dense_qr_frame_with_arena next x b w A R a pc
    bits input span old biorth ordered dual_bound normalized (mat false) (mat true) pt atbl (tab false) (tab true) dense dim rank
  obtain ⟨oldTables,newPlace⟩:=matched_bank_after_dense (Q:=A) (b:=b ⟨k,next⟩) ⟨mat,tab,pt,atbl⟩ place before front hi hr hm
  exact ⟨t,f,B,T,run,halt,price,area,cert,physical,unit_columns_extend units unit keep,oldTables,newPlace,keep,keepR,
    (hi _ (by decide) (by decide) (by decide) (by decide)).trans rank,qp,rp,front,hm,hi⟩
end NLARootMixedQR
end
