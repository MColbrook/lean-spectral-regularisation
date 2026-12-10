module

public import SpectralRegularisation.Implementation.RootBatchReferenceVisitWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def listStencil (K:ℕ):List (Offset K):=(Finset.univ:Finset (Offset K)).toList
theorem list_stencil (K:ℕ):(listStencil K).Nodup ∧ (∀ o:Offset K,o∈listStencil K) ∧
    (listStencil K).length=(2*K+1)^2:=by
  classical
  refine ⟨Finset.nodup_toList _,?_,?_⟩
  · intro o;simp [listStencil]
  · simp [listStencil,Offset,pow_two]

def gatherWindow (K:ℕ):Program:=visitWindow K (listStencil K)
theorem gather_window {n:ℕ} (x:Fin n→ℂ) (h start K:ℕ) (I:GridKey)
    (a:MachineState) (pc:a.pc=0) (rad:∀ i,‖x i‖≤2) (ready:WindowReady x h start I a):
    ∃ (t:ℕ) (f:MachineState) (xs:List (Fin n)),execute (gatherWindow K) t a=some f ∧ Halted (gatherWindow K) f ∧
      t≤(16*Nat.clog 2 (n+1)+66)*(2*K+1)^2+11*xs.length ∧ f.indices 31=a.indices 31+xs.length ∧
      xs.Nodup ∧ (∀ i:Fin n,i∈xs ↔ sourceKey (cellWidth h) (x i)∈neighbors K I) ∧
      StoredOrdinals xs (a.indices 31) f.memory ∧ WindowReady x h start I f ∧
      (∀ z,z<a.indices 31 ∨ a.indices 31+xs.length≤z → f.memory z=a.memory z) ∧
      (∀ k,windowIndexKept k → f.indices k=a.indices k) ∧ ∀ k,windowRealKept k → f.registers k=a.registers k:=by
  classical
  obtain ⟨nodup,all,sz⟩:=list_stencil K
  obtain ⟨t,f,xs,run,hf,cost,front,nd,mem,words,again,rest,fi,fr⟩:=visit_window x h start K I rad (listStencil K) nodup a pc ready
  rw [sz] at cost
  refine ⟨t,f,xs,run,hf,cost,front,nd,?_,words,again,rest,fi,fr⟩
  intro i;rw [mem]
  constructor
  · rintro ⟨o,_,key⟩;apply Finset.mem_image.mpr;exact ⟨o,Finset.mem_univ _,key.symm⟩
  · intro hit;obtain ⟨o,_,eq⟩:=Finset.mem_image.mp hit;exact ⟨o,all o,eq.symm⟩

theorem zero_window_center (I J:GridKey):J∈neighbors 0 I ↔ J=I:=by
  classical
  constructor
  · intro hit;obtain ⟨o,_,eq⟩:=Finset.mem_image.mp hit
    have X:o.1.val=0:=by have:=o.1.isLt;omega
    have Y:o.2.val=0:=by have:=o.2.isLt;omega
    simpa [offsetCell,X,Y] using eq.symm
  · intro eq;subst J
    exact Finset.mem_image.mpr ⟨(0,0),Finset.mem_univ _,by simp [offsetCell]⟩
end NLARootBatch.MomentGeometry
end
