module

public import SpectralRegularisation.Implementation.RootBatchReferenceSourcePathBodyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 17000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode

def pathSize (T:ℕ):ℕ:=2*(T+1)
def PathWords {N:ℕ} (x:Fin N→ℂ) (T B:ℕ) (mem:ℕ→ℝ) (i:Fin N):Prop:=
  ∀ h,h≤T → mem (B+i.val*pathSize T + h)=(((sourceKey (cellWidth h) (x i)).1:ℤ):ℝ) ∧
    mem (B+i.val*pathSize T+(T+1)+h)=(((sourceKey (cellWidth h) (x i)).2:ℤ):ℝ)
def PathTables {N:ℕ} (x:Fin N→ℂ) (T B P:ℕ) (a:MachineState) (j:ℕ) (s:MachineState):Prop:=
  s.indices 31=B+j*pathSize T ∧ s.indices 190302=T ∧ s.indices 190330=P ∧
  (∀ i:Fin N,i.val<j → PathWords x T B s.memory i) ∧
  (∀ y,y<B ∨ B+j*pathSize T≤y → s.memory y=a.memory y) ∧
  (∀ k,k∉axisUsed → (k<190332 ∨ 190335<k) → s.indices k=a.indices k) ∧
  ∀ k,k<190300 ∨ 190321<k → s.registers k=a.registers k

theorem source_tables_step {N:ℕ} (x:Fin N→ℂ) (T B P:ℕ) (a:MachineState)
    (range:P+2*N≤B) (pole:∀ i:Fin N,a.memory (P+2*i.val)=(x i).re ∧ a.memory (P+2*i.val+1)=(x i).im)
    (rad:∀ i,‖x i‖≤2):StepContract sourcePathBody N (PathTables x T B P a) (fun _=>28*(T+1)+43):=by
  intro j lt s atJ H
  obtain ⟨front,depth,base,past,outside,oldIx,oldRx⟩:=H
  let i:Fin N:=⟨j,lt⟩
  have re:s.memory (s.indices 190330+2*s.indices 181220)=(x i).re:=by
    rw [base,atJ.number,outside _ (Or.inl (by omega))];exact (pole i).1
  have im:s.memory (s.indices 190330+2*s.indices 181220+1)=(x i).im:=by
    rw [base,atJ.number,outside _ (Or.inl (by omega))];exact (pole i).2
  obtain ⟨u,f,ex,halt,time,ff,words,frame,number,count,one,d,p,ix,rx⟩:=source_path_body s atJ.pc (x i) T (rad i) depth re im
  have add:B+(j+1)*pathSize T=s.indices 31+pathSize T:=by rw [front,Nat.add_mul];simp;omega
  refine ⟨_,_,ex,halt,number.trans atJ.number,count.trans atJ.count,one,?_,time⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [after_group_index_frame _ _ (by decide),add];exact ff
  · exact (after_group_index_frame _ _ (by decide)).trans d
  · exact (after_group_index_frame _ _ (by decide)).trans (p.trans base)
  · intro v hv h hh
    rcases Nat.eq_or_lt_of_le (show v.val≤j by omega) with eq|less
    · have same:v=i:=Fin.ext eq
      subst v
      change f.memory (B+j*pathSize T+h)=_ ∧ f.memory (B+j*pathSize T+(T+1)+h)=_
      rw [←front];exact words h hh
    · have step:v.val+1≤j:=by omega
      have lengths:=Nat.mul_le_mul_right (pathSize T) step
      rw [Nat.add_mul,one_mul] at lengths
      have a1:B+v.val*pathSize T+h<s.indices 31:=by rw [front];dsimp [pathSize] at *;omega
      have a2:B+v.val*pathSize T+(T+1)+h<s.indices 31:=by rw [front];dsimp [pathSize] at *;omega
      change f.memory (B+v.val*pathSize T+h)=_ ∧ f.memory (B+v.val*pathSize T+(T+1)+h)=_
      rw [frame _ (Or.inl a1),frame _ (Or.inl a2)];exact past v less h hh
  · intro y out;change f.memory y=_
    have far:y<s.indices 31 ∨ s.indices 31+2*(T+1)≤y:=by rw [add] at out;dsimp [pathSize] at *;omega
    rw [frame _ far];apply outside;rw [add] at out;omega
  · intro k hk w
    rw [after_group_index_frame _ _ (by intro eq;subst k;exact hk (by decide))]
    exact (ix k hk w).trans (oldIx k hk w)
  · intro k h;exact (rx k h).trans (oldRx k h)

theorem generate_all_source_paths {N:ℕ} (x:Fin N→ℂ) (T:ℕ) (a:MachineState) (pc:a.pc=0)
    (count:a.indices 180012=N) (depth:a.indices 190302=T) (range:a.indices 190330+2*N≤a.indices 31)
    (pole:∀ i:Fin N,a.memory (a.indices 190330+2*i.val)=(x i).re ∧ a.memory (a.indices 190330+2*i.val+1)=(x i).im)
    (rad:∀ i,‖x i‖≤2):
    ∃ t f,execute (countedGroups sourcePathBody) t a=some f ∧ Halted (countedGroups sourcePathBody) f ∧
      t≤N*(28*(T+1)+45)+4 ∧ f.indices 31=a.indices 31+N*pathSize T ∧
      (∀ i:Fin N,PathWords x T (a.indices 31) f.memory i) ∧
      (∀ y,y<a.indices 31 ∨ a.indices 31+N*pathSize T≤y → f.memory y=a.memory y) ∧
      (∀ k,k∉axisUsed → (k<190332 ∨ 190335<k) → f.indices k=a.indices k) ∧
      ∀ k,k<190300 ∨ 190321<k → f.registers k=a.registers k:=by
  let b:=groupStart a
  have init:PathTables x T (a.indices 31) (a.indices 190330) a 0 b:=by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · simp [b,groupStart,groupSetup,run,applyAssignment,destination,value]
    · simpa [b,groupStart,groupSetup,run,applyAssignment,destination,value] using depth
    · simp [b,groupStart,groupSetup,run,applyAssignment,destination,value]
    · intro i bad;omega
    · intro y _;exact congrFun (run_memory groupSetup a) y
    · intro k hk _;have h1:k≠181220:=by intro eq;subst k;exact hk (by decide)
      have h2:k≠183048:=by intro eq;subst k;exact hk (by decide)
      simp [b,groupStart,groupSetup,run,applyAssignment,destination,value,Function.update_apply,h1,h2]
    · intro k _;exact congrFun (run_reals groupSetup a) k
  obtain ⟨time,last,len,history,endAt,data,ex,halt,price⟩:=execute_counted_groups _ N _ _
    (source_tables_step x T (a.indices 31) (a.indices 190330) a range pole rad) a pc count init
  obtain ⟨front,_,_,all,other,ix,rx⟩:=data
  refine ⟨_,_,ex,halt,?_,front,fun i=>all i i.isLt,other,ix,rx⟩
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at price
  have eq:N*(28*(T+1)+45)=N*(28*(T+1)+43)+2*N:=by ring
  omega
end NLARootBatch.MomentGeometry
end
