module

public import SpectralRegularisation.Implementation.RootBatchExactHeadEnergyRowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
namespace NLARootBatch.ExactHead
open NLARootBatch.Gather NLAGeneralRectangularProductWords DeterministicSpectralRegularisation NLARootMixedQR NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode
def energyLoop:=code 187404 187400 187405 energyRow
def rowEnergy (a:MachineState) (j:ℕ):ℝ:=wordEnergy a.memory (a.indices 187402+2*(j*a.indices 187401)) (2*a.indices 187401)
theorem energy_congr {x y:ℕ→ℝ} (k b h:ℕ) (endAt:b+k≤h) (eq:∀ t,t<h → x t=y t):
    wordEnergy x b k=wordEnergy y b k:=by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => rw [wordEnergy,wordEnergy,eq _ (by omega),ih (b+1) (by omega)]
structure EnergyProgress (a f:MachineState) (j:ℕ):Prop where
  idx:∀ k,106<k → k≠187406 → k≠187404 → f.indices k=a.indices k
  frame:∀ x,x<a.indices 187403 ∨ a.indices 187403+j≤x → f.memory x=a.memory x
  words:∀ i,i<j → f.memory (a.indices 187403+i)=rowEnergy a i
theorem all_head_energies (a:MachineState) (pc:a.pc=0) (n d:ℕ) (cnt:a.indices 187400=n) (width:a.indices 187401=d)
    (start:a.indices 187404=0) (unit:a.indices 187405=1) (space:a.indices 187402+2*(n*d)≤a.indices 187403):
    ∃ t f,execute energyLoop t a=some f ∧ Halted energyLoop f ∧ t≤n*(10*d+19)+1 ∧ EnergyProgress a f n:=by
  have body (j:ℕ) (b:MachineState) (lt:j<n) (_:b.pc=0) (cursor:b.indices 187404=j)
      (cap:b.indices 187400=n) (one:b.indices 187405=1) (H:EnergyProgress a b j):
      ∃ t f,execute energyLoop t {b with pc:=1}=some f ∧ j*(10*d+19)+t+2≤(j+1)*(10*d+19) ∧
        energyLoop[f.pc]?=some (.indexAdd 187404 187404 187405 0) ∧ f.indices 187404=j ∧ f.indices 187400=n ∧ f.indices 187405=1 ∧
        EnergyProgress a (countedLoopBump f 187404 187405 0) (j+1):=by
    let c:={b with pc:=0}
    obtain ⟨h,go,hlt,val,idx⟩:=measure_head_row c rfl
    obtain ⟨step,stop⟩:=kernel_execute 187404 187400 187405 energyRow {b with pc:=1} h rfl _ go hlt
    have wid:c.indices 187401=d:=(H.idx _ (by decide) (by decide) (by decide)).trans width
    have dest:c.indices 187403=a.indices 187403:=H.idx _ (by decide) (by decide) (by decide)
    have src:c.indices 187402=a.indices 187402:=H.idx _ (by decide) (by decide) (by decide)
    have cur:c.indices 187404=j:=cursor
    rw [wid,dest,src,cur] at val
    have room:a.indices 187402+2*(j*d)+2*d≤a.indices 187403:=by
      have m:=Nat.mul_le_mul_right d (show j+1≤n by omega)
      rw [Nat.add_mul,one_mul] at m;omega
    have E:wordEnergy c.memory (a.indices 187402+2*(j*d)) (2*d)=rowEnergy a j:=by
      unfold rowEnergy;rw [width]
      apply energy_congr _ _ _ room
      exact fun t ht=>H.frame t (Or.inl ht)
    rw [E] at val
    refine ⟨_,_,step,?_,stop,(idx _ (by decide) (by decide)).trans cursor,(idx _ (by decide) (by decide)).trans cap,
      (idx _ (by decide) (by decide)).trans one,⟨?_,?_,?_⟩⟩
    · rw [wid,Nat.add_mul,one_mul];omega
    · intro k hi ns nc
      simpa [countedLoopBump,relocateState,Function.update_of_ne nc] using (idx k hi ns).trans (H.idx k hi ns nc)
    · intro x hx
      change h.memory x=_
      rw [val,Function.update_of_ne (show x≠a.indices 187403+j by omega)]
      exact H.frame _ (by omega)
    · intro i hi;change h.memory (a.indices 187403+i)=_
      rw [val];by_cases eq:i=j
      · subst i;simp
      · rw [Function.update_of_ne (show a.indices 187403+i≠a.indices 187403+j by omega)];exact H.words i (by omega)
  obtain ⟨t,f,go,stop,_,_,_,done,time⟩:=counted_by_cost energyLoop 187404 187400 187405 0 1 (energyRow.length+1) n
    (fun i=>i*(10*d+19)) (by decide) (by decide) (guard_at ..) (fun j f=>EnergyProgress a f j) body n 0 a (by omega) pc start cnt unit
    ⟨fun _ _ _ _=>rfl,fun _ _=>rfl,fun _ h=>by omega⟩
  exact ⟨t,f,go,code_halted _ _ _ _ _ stop,by simpa using time,⟨done.idx,done.frame,done.words⟩⟩
end NLARootBatch.ExactHead
end
