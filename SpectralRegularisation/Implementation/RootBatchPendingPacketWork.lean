module

public import SpectralRegularisation.Implementation.RootBatchPendingFieldsWork

@[expose] public section

/-! Exact scalar, actual-factor and nominal-sign fields of one completed
copy sequence, including the preservation of older records. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log
open DeterministicSpectralRegularisation

theorem packet_words {n B k : ℕ} {a b : MachineState} (l : Layout n B k a b)
    (memo : b.memory=a.memory) (real : b.registers=a.registers)
    (away : SourcesAway n (recordBase n B k) a) :
    Packet n (recordBase n B k) a (Copy.images b fields (scalarState b).memory) := by
  let T:=recordBase n B k
  have sm : (scalarState b).memory=Function.update (Function.update a.memory T (a.registers 4)) (T+1) (a.registers 5):=by
    change Function.update (Function.update b.memory (b.indices 130819) (b.registers 4)) (b.indices 130820) (b.registers 5)=_
    rw [l.scalar,l.imag,real,memo]
  have prior (x : ℕ) (hx : x<T ∨ T+6*n+2≤x) : (scalarState b).memory x=a.memory x:=by
    rw [sm,Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
  have old (x : ℕ) (hx : x<T+2 ∨ T+6*n+2≤x) : Copy.images b fields (scalarState b).memory x=(scalarState b).memory x:=by
    apply Copy.images_outside
    intro p hp
    have bound:=field_bounds l p hp
    change T+2≤b.indices p.dst ∧ b.indices p.dst+b.indices p.len≤T+6*n+2 at bound
    unfold Copy.outside;omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · change Copy.images b fields _ T=_
    rw [old T (Or.inl (by omega)),sm,Function.update_of_ne (by omega),Function.update_self]
  · change Copy.images b fields _ (T+1)=_
    rw [old (T+1) (Or.inl (by omega)),sm,Function.update_self]
  · intro j hj
    have w:=packet_field l away (scalarState b).memory prior aPort [] [bPort,uPort,vPort] rfl
      (by simp [aPort,bPort,uPort,vPort]) j (by simpa only [aPort,l.double] using hj)
    simpa only [aPort,l.actualA,l.src _ (by decide : 130803≤130803) (by decide : 130803≤130806)] using w
  · intro j hj
    have w:=packet_field l away (scalarState b).memory prior bPort [aPort] [uPort,vPort] rfl
      (by simp [bPort,uPort,vPort]) j (by simpa only [bPort,l.double] using hj)
    simpa only [bPort,l.actualB,l.src _ (by decide : 130803≤130804) (by decide : 130804≤130806)] using w
  · intro j hj
    have w:=packet_field l away (scalarState b).memory prior uPort [aPort,bPort] [vPort] rfl
      (by simp [uPort,vPort]) j (by simpa only [uPort,l.nword] using hj)
    simpa only [uPort,l.nominalU,l.src _ (by decide : 130803≤130805) (by decide : 130805≤130806)] using w
  · intro j hj
    have w:=packet_field l away (scalarState b).memory prior vPort [aPort,bPort,uPort] [] rfl
      (by simp) j (by simpa only [vPort,l.nword] using hj)
    simpa only [vPort,l.nominalV,l.src _ (by decide : 130803≤130806) (by decide : 130806≤130806)] using w
  · intro x hx
    exact (old x (by change x<T ∨ T+6*n+2≤x at hx;omega)).trans (prior x hx)

end NLARootBatch.Log
end
