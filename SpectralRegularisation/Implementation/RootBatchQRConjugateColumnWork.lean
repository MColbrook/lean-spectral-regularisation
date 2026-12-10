module

public import SpectralRegularisation.Implementation.RootBatchCachedConjugationWork
public import SpectralRegularisation.Implementation.RootBatchQRTableFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient
def qrCopyColumnArgs : List Assignment:=[.literal 178099 0,.literal 178098 2,.add 133030 178100 178099,
  .add 178160 107 178099,.add 133031 107 178099,.add 133032 31 178099,.add 178161 31 178099,
  .mul 178098 178098 178100,.add 31 31 178098]
def qrCopyColumn:=sequenceProgram (program qrCopyColumnArgs) conjugateCached
theorem qr_conjugate_column (a : MachineState) (pc : a.pc=0) (N : ℕ) (dim : a.indices 178100=N)
    (span : a.indices 107+2*N≤a.indices 31) :
    ∃ t f,execute qrCopyColumn t a=some f ∧ Halted qrCopyColumn f ∧ t≤49*N+49 ∧
      f.indices 178160=a.indices 107 ∧ f.indices 178161=a.indices 31 ∧ f.indices 31=a.indices 31+2*N ∧
      (∀ i<N,complexWord f.memory (f.indices 178161+2*i)=star (complexWord a.memory (a.indices 107+2*i))) ∧
      QRTableFrame a f ∧ ∀ k,178162≤k → f.indices k=a.indices k:=by
  obtain ⟨e,h,_⟩:=program_correct qrCopyColumnArgs a pc
  let c:={run qrCopyColumnArgs a with pc:=0}
  have cfg : c.indices 133030=N ∧ c.indices 133031=a.indices 107 ∧ c.indices 133032=a.indices 31 ∧
      c.indices 31=a.indices 31+2*N ∧ c.indices 178160=a.indices 107 ∧ c.indices 178161=a.indices 31:=by
    simp [c,qrCopyColumnArgs,run,applyAssignment,destination,value,dim]
  obtain ⟨sz,src,dst,top,pr,ad⟩:=cfg
  obtain ⟨t,f,go,hh,cost,vals,old,front,ix,re⟩:=conjugate_cached_block c rfl
    (by rw [src,sz,top];omega) (by rw [dst,sz,top])
  have mem : c.memory=a.memory:=run_memory _ _
  have cfrom (k : ℕ) (lo : 178100≤k) (e1 : k≠178160) (e2 : k≠178161) : c.indices k=a.indices k:=by
    have a0 : k≠31:=by omega
    have a1 : k≠133030:=by omega
    have a2 : k≠133031:=by omega
    have a3 : k≠133032:=by omega
    have a4 : k≠178098:=by omega
    have a5 : k≠178099:=by omega
    simp [c,qrCopyColumnArgs,run,applyAssignment,destination,value,Function.update_of_ne a0,Function.update_of_ne a1,Function.update_of_ne a2,Function.update_of_ne a3,Function.update_of_ne a4,Function.update_of_ne a5,Function.update_of_ne e1,Function.update_of_ne e2]
  have pub : f.indices 178161=a.indices 31:=(ix _ (by decide)).trans ad
  have keep (x : ℕ) (hx : x<a.indices 31) : f.memory x=a.memory x:=(old x (by rw [top];omega) (Or.inl (dst ▸ hx))).trans (congrFun mem x)
  rw [sz,src,dst,mem] at vals
  rw [sz] at cost
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ e h go,halted_sequence _ _ _ hh,?_,(ix _ (by decide)).trans pr,pub,front.trans top,?_,?_,?_⟩
  · change 9+1+t≤_;omega
  · intro i hi;change complexWord f.memory (f.indices 178161+2*i)=_;rw [pub];exact vals i hi
  · refine ⟨?_,keep,fun k hk lt _ _=>(ix k (by omega)).trans (cfrom k hk (by omega) (by omega)),fun k hi=>(re k (by omega)).trans (congrFun (run_reals qrCopyColumnArgs a) k)⟩
    change a.indices 31≤f.indices 31;rw [front,top];omega
  · intro k hk;exact (ix k (by omega)).trans (cfrom k (by omega) (by omega) (by omega))
end NLARootBatch.Packed
end
