module

public import SpectralRegularisation.Implementation.RootBatchReferenceWriteTargetOffsetWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSpatialPrefixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def recordsForOffsets (K:ℕ):List (Offset K)→Program
  | []=>[.halt]
  | o::os=>sequenceProgram (writeOffsetRecord K o) (recordsForOffsets K os)
def StoredCandidate {n:ℕ} (x:Fin n→ℂ) (z:ℂ) (T h:ℕ) (I:GridKey) (B:ℕ) (mem:ℕ→ℝ):Prop:=
  ∃ l u bit,LocatedRange x h I l u ∧ (bit=1 ↔ I∈acceptedKeys x z T h) ∧ (bit=0 ∨ bit=1) ∧ TargetRecord I l bit B mem
theorem StoredCandidate.copy {n:ℕ} {x:Fin n→ℂ} {z:ℂ} {T h:ℕ} {I:GridKey} {B:ℕ} {a f:ℕ→ℝ}
    (old:StoredCandidate x z T h I B a) (words:∀ y,B≤y → y<B+4 → f y=a y):StoredCandidate x z T h I B f:=by
  obtain ⟨l,u,bit,range,accepted,binary,record⟩:=old
  refine ⟨l,u,bit,range,accepted,binary,?_⟩
  exact ⟨(words B (by omega) (by omega)).trans record.accepted,(words (B+1) (by omega) (by omega)).trans record.first,
    (words (B+2) (by omega) (by omega)).trans record.xword,(words (B+3) (by omega) (by omega)).trans record.yword⟩

theorem target_offset_records {n T h:ℕ} (x:Fin n→ℂ) (z:ℂ) (K start:ℕ) (I:GridKey) (os:List (Offset K))
    (a:MachineState) (pc:a.pc=0) (rad:∀ i,‖x i‖≤2) (ready:WindowReady x h start I a) (table:OrdinalBank n a)
    (depth:a.indices 190302=T) (fit:h≤T) (room:a.indices 190340+n*pathSize T≤a.indices 31)
    (paths:∀ i,PathWords x T (a.indices 190340) a.memory i) (point:pointAt a=z):
    ∃ t f,execute (recordsForOffsets K os) t a=some f ∧ Halted (recordsForOffsets K os) f ∧
      t≤os.length*(27*Nat.clog 2 (n+1)+202) ∧ f.indices 31=a.indices 31+4*os.length ∧
      (∀ j (lt:j<os.length),StoredCandidate x z T h (offsetCell K I os[j]) (a.indices 31+4*j) f.memory) ∧
      WindowReady x h start I f ∧ OrdinalBank n f ∧ (∀ y,y<a.indices 31 ∨ a.indices 31+4*os.length≤y → f.memory y=a.memory y) ∧
      (∀ k,recordKept k → f.indices k=a.indices k) ∧ ∀ k,recordRealKept k → f.registers k=a.registers k:=by
  induction os generalizing a with
  | nil=>
    refine ⟨0,_,rfl,?_,by simp,by simp,?_,ready,table,?_,?_,?_⟩
    · simp [recordsForOffsets,Halted,pc]
    · intro j lt;simp at lt
    · intros;rfl
    · intros;rfl
    · intros;rfl
  | cons o os ih=>
    obtain ⟨u,b,l,w,bit,one,hb,uc,base,range,valid,binary,stored,r,t,keep,idx,reg⟩:=write_offset_record x z K start I o a pc rad ready table depth fit paths point
    let e:={b with pc:=0}
    have ef:e.indices 31=a.indices 31+4:=base
    have ptr:e.indices 190340=a.indices 190340:=idx 190340 (by decide)
    have pathReady:∀ i,PathWords x T (e.indices 190340) e.memory i:=by
      rw [ptr];exact path_from_prefix x T _ (a.indices 31) _ _ room (fun y lt=>keep y (Or.inl lt)) paths
    have pt:pointAt e=z:=by rw [←point];apply Complex.ext <;> first | exact reg 190410 (by decide) | exact reg 190411 (by decide)
    obtain ⟨v,f,more,hf,vc,front,rows,ready',table',free,fi,fr⟩:=ih e rfl (r.at_pc 0) ⟨t.bound,t.words⟩
      ((idx 190302 (by decide)).trans depth) (by rw [ptr,ef];omega) pathReady pt
    rw [ef] at rows front free
    refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ one hb more,halted_sequence _ _ _ hf,?_,?_,?_,ready'.relocated _,⟨table'.bound,table'.words⟩,?_,
      fun k q=>(fi k q).trans (idx k q),fun k q=>(fr k q).trans (reg k q)⟩
    · change u+1+v≤_;simp only [List.length_cons,Nat.add_mul,Nat.one_mul];omega
    · change f.indices 31=_;rw [front,List.length_cons];omega
    · intro j lt;cases j with
      | zero=>
        simp only [List.getElem_cons_zero,Nat.mul_zero,Nat.add_zero]
        have old:StoredCandidate x z T h (offsetCell K I o) (a.indices 31) b.memory:=⟨l,w,bit,range,valid,binary,stored⟩
        apply old.copy;intro y low high;exact free y (Or.inl high)
      | succ j=>
        have cap:j<os.length:=by simpa using lt
        have row:=rows j cap
        simpa only [relocateState,List.getElem_cons_succ,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using row
    · intro y outside
      simp only [List.length_cons] at outside
      have fr:y<a.indices 31+4 ∨ a.indices 31+4+4*os.length≤y:=by omega
      have fb:y<a.indices 31 ∨ a.indices 31+4≤y:=by omega
      exact (free y fr).trans (keep y fb)
end NLARootBatch.MomentGeometry
end
