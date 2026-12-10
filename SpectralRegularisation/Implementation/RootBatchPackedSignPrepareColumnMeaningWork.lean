module

public import SpectralRegularisation.Implementation.RootBatchPackedSignPrepareCellWork

@[expose] public section

/-! The descending column recurrence and the disjoint increments to the
row-bias array. The source rectangle lies before the bias buffer. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.Packed.Prepare
open DeterministicSpectralRegularisation

def suffixSum (rows left : ℕ) (B : ℝ) (d : ℕ→ℝ) :=
  ∑ i∈Finset.range (rows-left),d (left+i)*B^i

theorem suffix_next (rows j : ℕ) (B : ℝ) (d : ℕ→ℝ) (hj : j<rows) :
    suffixSum rows j B d=suffixSum rows (j+1) B d*B+d j := by
  unfold suffixSum
  rw [show rows-j=(rows-(j+1))+1 by omega,Finset.sum_range_succ',Finset.sum_mul]
  simp only [Nat.add_zero,pow_zero,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show j+(i+1)=j+1+i by omega,pow_succ];ring

def matrixCell (a : MachineState) (i : ℕ) := a.memory (a.indices 131042+(i*a.indices 131041+a.indices 131045))
def packedSuffix (a : MachineState) (j : ℕ) := suffixSum (a.indices 131040) j (a.registers 131041)
  (fun i=>matrixCell a i+a.registers 131042)

structure ColumnInv (a s : MachineState) (j : ℕ) : Prop where
  count : s.indices 131046=j
  bound : j≤a.indices 131040
  sum : s.registers 131040=packedSuffix a j
  indices : ∀ i,i≠131046 → i≠131056 → i≠131057 → s.indices i=a.indices i
  registers : ∀ i,i≠131040 → i≠131056 → i≠131057 → i≠131058 → s.registers i=a.registers i
  used : ∀ i,j ≤ i → i<a.indices 131040 →
    s.memory (a.indices 131043+i)=a.memory (a.indices 131043+i)+a.registers 131042*matrixCell a i
  preserve : ∀ x,(x<a.indices 131043+j ∨ a.indices 131043+a.indices 131040≤x) → s.memory x=a.memory x

theorem column_start (a : MachineState) (start : a.indices 131046=a.indices 131040) (acc0 : a.registers 131040=0) :
    ColumnInv a a (a.indices 131040) := by
  refine ⟨start,le_rfl,?_,fun _ _ _ _=>rfl,fun _ _ _ _ _=>rfl,?_,fun _ _=>rfl⟩
  · simp [acc0,packedSuffix,suffixSum]
  · intro i low high;omega

theorem column_step {a s : MachineState} {j : ℕ} (h : ColumnInv a s (j+1))
    (one : a.indices 131047=1) (col : a.indices 131045<a.indices 131041)
    (away : a.indices 131042+a.indices 131040*a.indices 131041≤a.indices 131043) :
    ColumnInv a (cellState {s with pc:=0}) j := by
  let z:={s with pc:=0}
  have jlt : j<a.indices 131040:=by have:=h.bound;omega
  have nr : row z=j:=by simp [row,z,h.count,h.indices 131047 (by decide) (by decide) (by decide),one]
  have ixn:=h.indices 131041 (by decide) (by decide) (by decide)
  have ixc:=h.indices 131045 (by decide) (by decide) (by decide)
  have ixb:=h.indices 131043 (by decide) (by decide) (by decide)
  have ixp:=h.indices 131042 (by decide) (by decide) (by decide)
  have rb:=h.registers 131041 (by decide) (by decide) (by decide) (by decide)
  have rh:=h.registers 131042 (by decide) (by decide) (by decide) (by decide)
  have span : j*a.indices 131041+a.indices 131045<a.indices 131040*a.indices 131041:=by
    calc
      _ < j*a.indices 131041+a.indices 131041 := Nat.add_lt_add_left col _
      _ = (j+1)*a.indices 131041 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have read : entry z=matrixCell a j:=by
    simp only [entry,source,nr,z,ixn,ixc,ixp,matrixCell]
    apply h.preserve
    exact Or.inl (by omega)
  have bias : biasPtr z=a.indices 131043+j:=by simp only [biasPtr,nr,z,ixb]
  have fresh : z.memory (biasPtr z)=a.memory (a.indices 131043+j):=by
    rw [bias];exact h.preserve _ (Or.inl (by omega))
  obtain ⟨_,_,endRow,tot,mem,ix,reg⟩:=cell_correct z rfl
  have new : newBias z=a.memory (a.indices 131043+j)+a.registers 131042*matrixCell a j:=by
    unfold newBias
    rw [fresh,read]
    change _+s.registers 131042*_= _
    rw [rh]
  refine ⟨endRow.trans nr,jlt.le,?_,?_,?_,?_,?_⟩
  · rw [tot]
    change s.registers 131040*s.registers 131041+(entry z+s.registers 131042)=_
    rw [h.sum,rb,rh,read]
    exact (suffix_next _ _ _ _ jlt).symm
  · intro i h1 h2 h3;exact (ix i h1 h2 h3).trans (h.indices i h1 h2 h3)
  · intro i h1 h2 h3 h4;exact (reg i h1 h2 h3 h4).trans (h.registers i h1 h2 h3 h4)
  · intro i lo hi
    rw [mem,bias,new]
    by_cases eq : i=j
    · subst i;simp
    · rw [Function.update_of_ne (show a.indices 131043+i≠a.indices 131043+j by omega)]
      exact h.used i (by omega) hi
  · intro x hx
    rw [mem,bias,Function.update_of_ne (show x≠a.indices 131043+j by omega)]
    exact h.preserve x (by omega)

end NLARootBatch.Packed.Prepare
end
