module

public import SpectralRegularisation.Implementation.RootBatchPackedSignPreparePublishWork

@[expose] public section

/-! Running multi-column table: the published columns contain exactly
the radix encodings, and each row bias contains its partial row sum. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Packed.Prepare
open DeterministicSpectralRegularisation

def word (a : MachineState) (i j : ℕ) := a.memory (a.indices 131042+(i*a.indices 131041+j))
def partialBias (a : MachineState) (i j : ℕ) :=
  a.memory (a.indices 131043+i)+a.registers 131042*(∑ k∈Finset.range j,word a i k)
def packedColumn (a : MachineState) (j : ℕ) :=
  ∑ i∈Finset.range (a.indices 131040),(word a i j+a.registers 131042)*a.registers 131041^i

structure Table (a s : MachineState) (j : ℕ) : Prop where
  pos : s.indices 131045=j
  bound : j≤a.indices 131041
  indices : ∀ i,i<131045 ∨ 131059 < i → s.indices i=a.indices i
  registers : ∀ i,i<131040 ∨ (131040 < i ∧ i<131056) ∨ 131058 < i → s.registers i=a.registers i
  biases : ∀ i<a.indices 131040,s.memory (a.indices 131043+i)=partialBias a i j
  columns : ∀ i<j,s.memory (a.indices 131044+i)=packedColumn a i
  preserve : ∀ x,(x<a.indices 131043 ∨ a.indices 131043+a.indices 131040≤x) →
    (x<a.indices 131044 ∨ a.indices 131044+j≤x) → s.memory x=a.memory x

theorem table_zero (a : MachineState) (j : a.indices 131045=0) : Table a a 0 := by
  refine ⟨j,Nat.zero_le _,fun _ _=>rfl,fun _ _=>rfl,?_,?_,fun _ _ _=>rfl⟩
  · intro i _;simp [partialBias]
  · intro i hi;omega

theorem table_next {a s : MachineState} {j : ℕ} (h : Table a s j) (next : j<a.indices 131041)
    (apart : a.indices 131042+a.indices 131040*a.indices 131041≤a.indices 131043)
    (out : a.indices 131043+a.indices 131040≤a.indices 131044) :
    ∃ t f,execute body t {s with pc:=0}=some f ∧ Halted body f ∧ t≤15*a.indices 131040+10 ∧ Table a f (j+1) := by
  let z:={s with pc:=0}
  have rows:=h.indices 131040 (by decide)
  have len:=h.indices 131041 (by decide)
  have mat:=h.indices 131042 (by decide)
  have bias:=h.indices 131043 (by decide)
  have cols:=h.indices 131044 (by decide)
  have radix:=h.registers 131041 (by decide)
  have factor:=h.registers 131042 (by decide)
  have cellEq (i : ℕ) (hi : i<a.indices 131040) : matrixCell z i=word a i j:=by
    simp only [matrixCell,word,z,mat,len,h.pos]
    have span : i*a.indices 131041+j<a.indices 131040*a.indices 131041:=by
      calc
        _ < i*a.indices 131041+a.indices 131041 := Nat.add_lt_add_left next _
        _ = (i+1)*a.indices 131041 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    exact h.preserve _ (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨t,f,ex,halt,cost,jEnd,pub,updated,safe,ix,reg⟩:=one_column z rfl
    (by simpa only [z,h.pos,len] using next) (by simpa only [z,mat,rows,len,bias] using apart)
    (by simpa only [z,bias,rows,cols] using out)
  refine ⟨t,f,ex,halt,by simpa only [z,rows] using cost,?_,by omega,?_,?_,?_,?_,?_⟩
  · exact jEnd.trans (by simp only [z,h.pos])
  · intro i hi;exact (ix i hi).trans (h.indices i hi)
  · intro i hi;exact (reg i hi).trans (h.registers i hi)
  · intro i hi
    have old:=h.biases i hi
    have new:=updated i (by simpa only [z,rows] using hi)
    change f.memory (s.indices 131043+i)=s.memory (s.indices 131043+i)+s.registers 131042*matrixCell z i at new
    rw [bias,factor] at new
    rw [new,old,cellEq i hi]
    simp only [partialBias,Finset.sum_range_succ];ring
  · intro i hi
    by_cases eq : i=j
    · subst i
      change f.memory (s.indices 131044+s.indices 131045)=∑ i∈Finset.range (s.indices 131040),
        (matrixCell z i+s.registers 131042)*s.registers 131041^i at pub
      rw [cols,h.pos,rows,radix,factor] at pub
      rw [pub]
      exact Finset.sum_congr rfl (fun i hi=>by rw [cellEq i (Finset.mem_range.mp hi)])
    · have eqOld:=safe (a.indices 131044+i) (Or.inr (by simp only [z,bias,rows];omega))
        (by simp only [z,cols,h.pos];omega)
      exact eqOld.trans (h.columns i (by omega))
  · intro v hv hc
    have p:=safe v (by simpa only [z,bias,rows] using hv) (by simp only [z,cols,h.pos];omega)
    exact p.trans (h.preserve v hv (by omega))

end NLARootBatch.Packed.Prepare
end
