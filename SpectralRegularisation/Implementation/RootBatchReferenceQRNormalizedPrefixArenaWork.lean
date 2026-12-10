module

public import SpectralRegularisation.Implementation.RootAssemblyQRExecutedPrefixAllocationWork
public import SpectralRegularisation.Implementation.RootBatchReferenceQRLiterallyComputedArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyQRExecutedPrefixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed
open scoped Matrix.Norms.L2Operator InnerProduct

theorem execute_allocated_qr_prefix_with_arena {n k:ℕ} (next:k<n) (x:Fin n→EuclideanSpace ℂ (Fin n)) (b:Fin n→ℕ)
    (w:Fin n→EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ)
    (a:MachineState) (pc:a.pc=0) (bits:a.indices 178103=b ⟨k,next⟩) (input:qrWords a (a.indices 178120) n=x ⟨k,next⟩)
    (span:a.indices 178120+2*n≤a.indices 31) (old:QRPrefix next.le x b A R)
    (biorth:∀ i l,w i (x l)=if i=l then 1 else 0) (ordered:∀ i j:Fin n,i<j → b j≤b i)
    (dual_bound:∀ i,‖w i‖≤((2^(b i):ℕ):ℝ)) (normalized:‖x ⟨k,next⟩‖≤2)
    (pr ad:Bool→ℕ→ℕ→ℝ) (prExact:∀ i l,groupEntry pr i.val l.val=A i l)
    (adExact:∀ i l,groupEntry ad i.val l.val=Aᴴ i l)
    (prStored:QRTableSource a false n k (b ⟨k,next⟩) pr) (adStored:QRTableSource a true n k (b ⟨k,next⟩) ad):
    ∃ (t:ℕ) (f:MachineState) (B:Matrix (Fin n) (Fin (k+1)) ℂ) (T:Matrix (Fin (k+1)) (Fin (k+1)) ℂ),
      execute computeAndPublishQRColumn t a=some f ∧ Halted computeAndPublishQRColumn f ∧
      t≤52000*(n+1)*(b ⟨k,next⟩+1)+58*n+18*k+552*b ⟨k,next⟩+408 ∧ f.indices 31=a.indices 31+26*n+22*k+4 ∧ QRPrefix next x b B T ∧
      storedColumn f (f.indices 107) (WithLp.toLp 2 (fun i=>B i (Fin.last k))) ∧
      storedColumn f (f.indices 109) (WithLp.toLp 2 (fun i=>T i (Fin.last k))) ∧ 0<f.registers 14 ∧
      (∀ i:Fin n,‖B i (Fin.last k)‖≤1) ∧
      (∀ i:Fin n,∀ l:Fin k,B i l.castSucc=A i l) ∧
      (∀ i l:Fin k,T i.castSucc l.castSucc=R i l) ∧
      a.indices 31≤f.indices 107 ∧ f.indices 107+2*n≤f.indices 109 ∧ QRTableFrame a f:=by
  obtain ⟨v,s,run,halt,first,area,frame,⟨data⟩⟩:=physically_compute_pass_with_arena next x b A R a pc bits input span old ordered normalized
    pr ad prExact adExact prStored adStored
  obtain ⟨u,f,physical,st,second,pos,unit,cert,qwords,rwords,qp,rp,endf,mem,idx,regs⟩:=
    physical_published_prefix next x b w A R s old data biorth ordered dual_bound prStored.budget normalized
  let q:EuclideanSpace ℂ (Fin n):=(f.registers 14:ℂ)⁻¹ • (x ⟨k,next⟩-data.y₁-data.y₂)
  let B:=extendColumns A q
  let T:=extendTriangular R (data.a₁+data.a₂) (f.registers 14)
  have sameQ:(WithLp.toLp 2 (fun i=>B i (Fin.last k)):EuclideanSpace ℂ (Fin n))=q:=by
    ext i;simp [B,extendColumns]
  have guard:QRTableFrame s f:=⟨by omega,mem,fun i hi _ _ _=>idx i (by omega),fun i hi=>regs i (by omega)⟩
  refine ⟨_,_,B,T,execute_sequence qrTwoPass publishCompletedQRColumn a s f v u run halt physical,
    halted_sequence _ _ _ st,by omega,show f.indices 31=_ by rw [endf,area];ring,cert,?_,rwords,pos,?_,?_,?_,?_,?_,?_⟩
  · rw [sameQ];exact qwords
  · intro i
    simpa [B,extendColumns] using (PiLp.norm_apply_le q i).trans unit
  · intro i l;simp [B,extendColumns]
  · intro i l;simp [T,extendTriangular]
  · exact frame.frontier.trans_eq qp.symm
  · change f.indices 107+2*n≤f.indices 109
    rw [qp,rp];omega
  · have out:=frame.trans guard
    exact ⟨out.frontier,out.oldmem,out.indices,out.reals⟩
end NLARootMixedQR
end
