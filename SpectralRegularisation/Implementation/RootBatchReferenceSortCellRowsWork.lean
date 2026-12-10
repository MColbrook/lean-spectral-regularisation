module

public import SpectralRegularisation.Implementation.RootBatchReferenceEmitLevelRowsWork
public import SpectralRegularisation.Implementation.FastL1RecordMergeSortRootWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory NLAFastL1RecordMergeSortRoot NLAFastL1RecordMergeSortProgram

theorem read_rows_of_records (mem:ℕ→ℝ) (B:ℕ) (rows:List Record)
    (known:∀ i (hi:i<rows.length),readRecord mem B i=rows[i]):ReadsRows mem B rows:=by
  induction rows generalizing B with
  | nil=>exact readsRows_nil mem B
  | cons v vs ih=>
    have first:=known 0 (by simp)
    have x:=congrArg key first
    have y:=congrArg label first
    have z:=congrArg payload first
    simp only [read_key,read_label,read_payload,Nat.mul_zero,Nat.add_zero,List.getElem_cons_zero] at x y z
    have tail:ReadsRows mem (B+3) vs:=by
      apply ih;intro i hi
      have atNext:=known (i+1) (by simpa using hi)
      have congrArgWord:readRecord mem (B+3) i=readRecord mem B (i+1):=by
        unfold readRecord;rw [show B+3+3*i=B+3*(i+1) by omega]
      exact congrArgWord.trans (by simpa using atNext)
    change NLARealMergeMemory.Reads mem B (recordsWords (v::vs))
    rw [recordsWords_cons]
    change NLARealMergeMemory.Reads mem B (key v::label v::payload v::recordsWords vs)
    intro i hi
    cases i with
    | zero=>simpa using x
    | succ i=>cases i with
      | zero=>simpa using y
      | succ i=>cases i with
        | zero=>simpa using z
        | succ j=>
          have span:j<(recordsWords vs).length:=by simp at hi;omega
          have next:=tail j span
          simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using next

def cellRows {n:ℕ} (x:Fin n→ℂ) (h:ℕ):List Record:=
  List.ofFn (fun i:Fin n=>cellRowRecord (sourceKey (cellWidth h) (x i)) i.val)
theorem reads_cell_rows {n:ℕ} (x:Fin n→ℂ) (h B:ℕ) (mem:ℕ→ℝ)
    (scene:∀ i,CellTableWords x h B mem i):ReadsRows mem B (cellRows x h):=by
  apply read_rows_of_records;intro i inside
  have lt:i<n:=by simpa [cellRows] using inside
  let j:Fin n:=⟨i,lt⟩
  obtain ⟨xw,yw,iw⟩:=scene j
  apply record_ext
  · simpa [cellRows,read_key,cellRowRecord,readRecord,mkRecord,key,label,payload,j] using xw
  · simpa [cellRows,read_label,cellRowRecord,readRecord,mkRecord,key,label,payload,j] using yw
  · simpa [cellRows,read_payload,cellRowRecord,readRecord,mkRecord,key,label,payload,j] using iw

theorem sort_cell_rows {n:ℕ} (x:Fin n→ℂ) (h B D:ℕ) (a:MachineState) (pc:a.pc=0)
    (scene:∀ i,CellTableWords x h B a.memory i) (count:a.indices 114310=n)
    (src:a.indices 114311=B) (dst:a.indices 114312=D) (split:D+3*n≤B ∨ B+3*n≤D):
    ∃ t f,execute sortProgram t a=some f ∧ Halted sortProgram f ∧
      ReadsRows f.memory (f.indices 114352) ((cellRows x h).mergeSort (fun p q=>decide (p≤q))) ∧
      (f.indices 114352=B ∨ f.indices 114352=D) ∧
      (∀ y,(y<B ∨ B+3*n≤y) → (y<D ∨ D+3*n≤y) → f.memory y=a.memory y) ∧
      (∀ k,k<114320 ∨ 114373≤k → f.indices k=a.indices k) ∧
      (∀ k,6≤k → f.registers k=a.registers k) ∧ t≤Nat.clog 2 n*(64*n+7)+7:=by
  have len:(cellRows x h).length=n:=by simp [cellRows]
  obtain ⟨t,f,ex,halt,_,read,ptr,mem,ix,rx,price⟩:=sortProgram_correct B D (cellRows x h) a pc
    (by simpa [len] using count) src dst (reads_cell_rows x h B a.memory scene) (by simpa [len] using split)
  exact ⟨t,f,ex,halt,read,ptr,by simpa only [len] using mem,ix,rx,by simpa only [len] using price⟩
end NLARootBatch.MomentGeometry
end
