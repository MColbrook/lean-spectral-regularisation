module

public import SpectralRegularisation.Implementation.RootBatchReferenceEmitCellRecordWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode
def recordWriterChanges:List ℕ:=[181220,183048,190347,190348,190349]
def CellTableWords {n:ℕ} (x:Fin n→ℂ) (h B:ℕ) (mem:ℕ→ℝ) (i:Fin n):Prop:=
  mem (B+3*i.val)=(((sourceKey (cellWidth h) (x i)).1:ℤ):ℝ) ∧
  mem (B+3*i.val+1)=(((sourceKey (cellWidth h) (x i)).2:ℤ):ℝ) ∧ mem (B+3*i.val+2)=(i.val:ℝ)
def CellTableProgress {n:ℕ} (x:Fin n→ℂ) (h B:ℕ) (a:MachineState) (j:ℕ) (s:MachineState):Prop:=
  (∀ i:Fin n,i.val<j → CellTableWords x h B s.memory i) ∧
  (∀ y,y<B ∨ B+3*j≤y → s.memory y=a.memory y) ∧
  (∀ k,k∉recordWriterChanges → s.indices k=a.indices k) ∧
  ∀ k,k<190347 ∨ 190349<k → s.registers k=a.registers k

theorem cell_table_step {n:ℕ} (x:Fin n→ℂ) (h T P B:ℕ) (a:MachineState)
    (depth:a.indices 190302=T) (level:a.indices 190345=h) (ptr:a.indices 190340=P)
    (dest:a.indices 190346=B) (ht:h≤T) (sep:P+n*pathSize T≤B)
    (paths:∀ i:Fin n,PathWords x T P a.memory i):
    StepContract emitCellRecord n (CellTableProgress x h B a) (fun _=>17):=by
  intro j more s atJ progress
  obtain ⟨past,frame,index,register⟩:=progress
  let i:Fin n:=⟨j,more⟩
  obtain ⟨f,run,stop,xw,yw,iw,away,keep⟩:=emit_cell_record s atJ.pc atJ.one
  have eqT: s.indices 190302=T:=(index _ (by decide)).trans depth
  have eqh:s.indices 190345=h:=(index _ (by decide)).trans level
  have eqP:s.indices 190340=P:=(index _ (by decide)).trans ptr
  have eqB:s.indices 190346=B:=(index _ (by decide)).trans dest
  rw [eqT,eqh,eqP,eqB,atJ.number] at xw yw
  rw [eqB,atJ.number] at iw away
  have room:P+j*pathSize T+(T+1)+h<B:=by
    have span:=Nat.mul_le_mul_right (pathSize T) more
    rw [Nat.succ_mul] at span;dsimp [pathSize] at span sep ⊢;omega
  have newRow:CellTableWords x h B f.memory i:=by
    obtain ⟨qx,qy⟩:=paths i h ht
    rw [frame _ (Or.inl (by omega))] at xw
    rw [frame _ (Or.inl room)] at yw
    exact ⟨xw.trans qx,yw.trans qy,iw⟩
  refine ⟨_,_,run,stop,((keep _ (by decide)).1).trans atJ.number,((keep _ (by decide)).1).trans atJ.count,
    ((keep _ (by decide)).1).trans atJ.one,?_,le_rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro v lt
    rcases Nat.eq_or_lt_of_le (show v.val≤j by omega) with same|earlier
    · have eq:v=i:=Fin.ext same
      change CellTableWords x h B f.memory v
      rw [eq];exact newRow
    · obtain ⟨px,py,pi⟩:=past v earlier
      change f.memory (B+3*v.val)=_ ∧ f.memory (B+3*v.val+1)=_ ∧ f.memory (B+3*v.val+2)=_
      rw [away _ (Or.inl (by omega)),away _ (Or.inl (by omega)),away _ (Or.inl (by omega))]
      exact ⟨px,py,pi⟩
  · intro y outside
    change f.memory y=_
    exact (away _ (by omega)).trans (frame _ (by omega))
  · intro k hk
    have notCurr:k≠181220:=by intro eq;subst k;exact hk (by decide)
    have out:k<190347 ∨ 190349<k:=by simp [recordWriterChanges] at hk;omega
    exact (after_group_index_frame _ _ notCurr).trans (((keep _ out).1).trans (index _ hk))
  · intro k out;exact ((keep _ out).2).trans (register _ out)

theorem emit_all_level_rows {n:ℕ} (x:Fin n→ℂ) (h T P B:ℕ) (a:MachineState) (pc:a.pc=0)
    (count:a.indices 180012=n) (depth:a.indices 190302=T) (level:a.indices 190345=h) (ptr:a.indices 190340=P)
    (dest:a.indices 190346=B) (ht:h≤T) (sep:P+n*pathSize T≤B) (paths:∀ i:Fin n,PathWords x T P a.memory i):
    ∃ t f,execute (countedGroups emitCellRecord) t a=some f ∧ Halted (countedGroups emitCellRecord) f ∧
      t≤19*n+4 ∧ (∀ i,CellTableWords x h B f.memory i) ∧
      (∀ y,y<B ∨ B+3*n≤y → f.memory y=a.memory y) ∧
      (∀ k,k∉recordWriterChanges → f.indices k=a.indices k) ∧
      ∀ k,k<190347 ∨ 190349<k → f.registers k=a.registers k:=by
  have start:CellTableProgress x h B a 0 (groupStart a):=by
    refine ⟨fun i hi=>False.elim (by omega),?_,?_,?_⟩
    · intro y _;exact congrFun (run_memory groupSetup a) y
    · intro k out;have one:k≠181220:=by intro eq;subst k;exact out (by decide)
      have two:k≠183048:=by intro eq;subst k;exact out (by decide)
      simp [groupStart,groupSetup,run,applyAssignment,value,destination,Function.update_apply,one,two]
    · intro k _;exact congrFun (run_reals groupSetup a) k
  obtain ⟨times,last,_,_,_,data,ex,halt,price⟩:=execute_counted_groups _ n _ _
    (cell_table_step x h T P B a depth level ptr dest ht sep paths) a pc count start
  obtain ⟨all,frames,indices,reals⟩:=data
  refine ⟨_,_,ex,halt,?_,fun i=>all i i.isLt,frames,indices,reals⟩
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at price;omega
end NLARootBatch.MomentGeometry
end
