module

public import SpectralRegularisation.Implementation.RootBatchReferenceMeasuredSpatialRoundWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode

structure SpatialPrefix {n d:ℕ} (x:Fin (n-d)→ℂ) (T B P:ℕ) (a:MachineState) (j:ℕ) (s:MachineState):Prop where
  frontier:s.indices 31=B+j*levelStorageWords (n-d)
  nword:s.indices 180000=n
  dword:s.indices 185150=d
  tword:s.indices 190302=T
  ptr:s.indices 190340=P
  radix:s.registers 190368=(2:ℝ)^j
  previous:∀ h,h<j → StoredSpatialLevel x h (B+h*levelStorageWords (n-d)) s.memory
  outside:∀ z,z<B ∨ B+j*levelStorageWords (n-d)≤z → s.memory z=a.memory z
  ix:∀ k,spatialRoundIndexKept k → s.indices k=a.indices k
  rx:∀ k,spatialRoundRealKept k → s.registers k=a.registers k

theorem path_from_prefix {m:ℕ} (x:Fin m→ℂ) (T P B:ℕ) (a s:ℕ→ℝ) (bound:P+m*pathSize T≤B)
    (same:∀ z,z<B → s z=a z) (paths:∀ i,PathWords x T P a i):∀ i,PathWords x T P s i:=by
  intro i h lo
  have step:i.val*pathSize T+pathSize T≤m*pathSize T:=by
    calc _=(i.val+1)*pathSize T:=by rw [Nat.add_mul,Nat.one_mul]
         _≤_:=Nat.mul_le_mul_right _ i.isLt
  have size:pathSize T=2*(T+1):=rfl
  rw [same _ (by omega),same _ (by omega)];exact paths i h lo

theorem spatial_round_step {n d:ℕ} (x:Fin (n-d)→ℂ) (T B P:ℕ) (a:MachineState)
    (bound:P+(n-d)*pathSize T≤B) (paths:∀ i,PathWords x T P a.memory i):
    StepContract spatialRound (T+1) (SpatialPrefix x T B P a)
      (fun _=>200*(n-d+1)*(Nat.clog 2 (n-d+1)+1)+12):=by
  intro j lt s head hist
  let W:=levelStorageWords (n-d)
  have path:∀ i,PathWords x T (s.indices 190340) s.memory i:=by
    rw [hist.ptr];exact path_from_prefix x T P B a.memory s.memory bound (fun z hz=>hist.outside z (Or.inl hz)) paths
  have room:s.indices 190340+(n-d)*pathSize T≤s.indices 31:=by rw [hist.ptr,hist.frontier];omega
  obtain ⟨u,f,go,hf,ord,cnt,one,cost,top,radix,new,frame,idx,reg⟩:=run_spatial_round n d T j x s head
    hist.nword hist.dword hist.tword hist.radix (by omega) room path
  have endpos:f.indices 31=B+(j+1)*W:=by rw [top,hist.frontier,Nat.add_mul,Nat.one_mul,Nat.add_assoc]
  have fixed(k:ℕ)(keep:spatialRoundIndexKept k):(afterGroup f).indices k=f.indices k:=by
    have diff:k≠181220:=by intro eq;subst k;exact keep.2 (by decide)
    simp [afterGroup,Function.update_apply,diff]
  refine ⟨u,f,go,hf,ord,cnt,one,?_,cost⟩
  refine ⟨?_,?_,?_,?_,?_,radix,?_,?_,?_,?_⟩
  · simpa only [afterGroup,Function.update_of_ne (by decide : (31:ℕ)≠181220)] using endpos
  · exact (fixed 180000 (by decide)).trans ((idx _ (by decide)).trans hist.nword)
  · exact (fixed 185150 (by decide)).trans ((idx _ (by decide)).trans hist.dword)
  · exact (fixed 190302 (by decide)).trans ((idx _ (by decide)).trans hist.tword)
  · exact (fixed 190340 (by decide)).trans ((idx _ (by decide)).trans hist.ptr)
  · intro h below
    rcases Nat.eq_or_lt_of_le (show h≤j by omega) with eq|old
    · subst h;rw [hist.frontier] at new;exact new
    · apply (hist.previous h old).transport
      intro z _ hi
      have cap:B+h*W+W≤B+j*W:=by
        have p:=Nat.mul_le_mul_right W old
        change (h+1)*W≤j*W at p;rw [Nat.add_mul,Nat.one_mul] at p;omega
      exact frame z (Or.inl (by rw [hist.frontier];exact lt_of_lt_of_le hi cap))
  · intro z outer
    change f.memory z=a.memory z
    have edge:B+(j+1)*W=B+j*W+W:=by rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc]
    have win:s.indices 31=B+j*W:=hist.frontier
    have safe:z<s.indices 31 ∨ s.indices 31+W≤z:=by change z<B ∨ B+(j+1)*W≤z at outer;rw [edge] at outer;omega
    exact (frame z safe).trans (hist.outside z (by change z<B ∨ B+j*W≤z;change z<B ∨ B+(j+1)*W≤z at outer;rw [edge] at outer;omega))
  · intro k keep;exact (fixed k keep).trans ((idx k keep).trans (hist.ix k keep))
  · intro k keep;exact (reg k keep).trans (hist.rx k keep)
end NLARootBatch.MomentGeometry
end
