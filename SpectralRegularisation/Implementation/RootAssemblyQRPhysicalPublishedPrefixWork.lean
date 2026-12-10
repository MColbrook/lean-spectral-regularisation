module

public import SpectralRegularisation.Implementation.RootAssemblyQRPublishBothColumnsWork
public import SpectralRegularisation.Implementation.RootAssemblyQRLivePassDataWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator InnerProduct

/-- The two actual output arrays are exactly the new Q column and the last
column of the growing triangular R. Both belong to the certified next prefix. -/
theorem physical_published_prefix {n k:ℕ} (next:k<n) (x:Fin n→EuclideanSpace ℂ (Fin n)) (b:Fin n→ℕ)
    (w:Fin n→EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ)
    (s:MachineState) (old:QRPrefix next.le x b A R) (data:CompletedQRPass next x b A s)
    (biorth:∀ i l,w i (x l)=if i=l then 1 else 0) (ordered:∀ i j:Fin n,i<j → b j≤b i)
    (dual_bound:∀ i,‖w i‖≤((2^(b i):ℕ):ℝ)) (budget:(2*n)^4≤2^(b ⟨k,next⟩)) (normalized:‖x ⟨k,next⟩‖≤2):
    let j:Fin n:=⟨k,next⟩
    let u:=x j-data.y₁-data.y₂
    ∃ (t:ℕ) (f:MachineState),let d:=f.registers 14;let q:EuclideanSpace ℂ (Fin n):=(d:ℂ)⁻¹ • u
      let B:=extendColumns A q
      let T:=extendTriangular R (data.a₁+data.a₂) d
      execute publishCompletedQRColumn t {s with pc:=0}=some f ∧ Halted publishCompletedQRColumn f ∧
      t≤22*n+18*k+552*b j+340 ∧ 0<d ∧ ‖q‖≤1 ∧ QRPrefix next x b B T ∧
      storedColumn f (f.indices 107) q ∧
      storedColumn f (f.indices 109) (WithLp.toLp 2 (fun i=>T i (Fin.last k))) ∧
      f.indices 107=s.indices 31 ∧ f.indices 109=s.indices 31+2*n+2 ∧ f.indices 31=s.indices 31+2*n+2+2*k+2 ∧
      (∀ a:ℕ,a<s.indices 31 → f.memory a=s.memory a) ∧ (∀ (i : ℕ), 111 ≤ i → f.indices i=s.indices i) ∧
      (∀ (i : ℕ), 18 ≤ i → f.registers i=s.registers i):=by
  intro j u
  obtain ⟨away,cap,certify⟩:=completed_pass_normalizer next x b w A R s data old biorth ordered dual_bound budget normalized
  obtain ⟨t,f,run,halt,clock,pos,dl,du,qp,_,rp,_,frontier,qwords,_,_,coef,re,im,frame,idx,regs⟩:=
    publish_completed_qr_column {s with pc:=0} k (b j) u rfl data.bits data.dim data.rank data.residual_span data.left_span data.right_span
      (fun i=>(data.residual i).1) (fun i=>(data.residual i).2) away cap
  let d:=f.registers 14
  let T:=extendTriangular R (data.a₁+data.a₂) d
  have unit : ‖((d:ℂ)⁻¹) • u‖≤1:=by
    have formula:=(normalized_formulas (ContinuousLinearMap.id ℂ _) u pos).2.1
    rw [formula]
    exact (div_le_one pos).mpr dl
  refine ⟨t,f,run,halt,clock,pos,unit,certify d dl du,by rw [qp];exact qwords,?_,qp,rp,frontier,
    fun a h=>frame a (Or.inl h),idx,regs⟩
  intro i
  refine Fin.lastCases ?_ (fun l=>?_) i
  · dsimp [T,d,storedColumn,extendTriangular]
    rw [rp]
    simpa [extendTriangular] using And.intro re im
  · have ii:=l.isLt
    have wr:=coef (2*l.val) (by omega)
    have wi:=coef (2*l.val+1) (by omega)
    change f.memory (s.indices 31+2*n+2+2*l.val)=s.memory (s.indices 178153+2*l.val)+s.memory (s.indices 178151+2*l.val) at wr
    change f.memory (s.indices 31+2*n+2+(2*l.val+1))=s.memory (s.indices 178153+(2*l.val+1))+s.memory (s.indices 178151+(2*l.val+1)) at wi
    simp only [←Nat.add_assoc] at wi
    rw [(data.coeff₁ l).1,(data.coeff₂ l).1] at wr
    rw [(data.coeff₁ l).2,(data.coeff₂ l).2] at wi
    rw [rp]
    simpa [T,extendTriangular] using And.intro wr wi
end NLARootMixedQR
end
