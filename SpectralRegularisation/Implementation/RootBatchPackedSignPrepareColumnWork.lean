module

public import SpectralRegularisation.Implementation.RootBatchPackedSignPrepareColumnMeaningWork
public import SpectralRegularisation.Implementation.RootBatchPackedSignScanControlWork

@[expose] public section

/-! All entries of a fixed preprocessed column are read from the given
row-major rectangle. They update every row bias and the Horner value. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed.Prepare
open DeterministicSpectralRegularisation

def columnCode := Scan.code 131048 131046 cell

theorem packed_column (a : MachineState) (pc : a.pc=0) (full : a.indices 131046=a.indices 131040)
    (start : a.registers 131040=0) (one : a.indices 131047=1) (zero : a.indices 131048=0)
    (col : a.indices 131045<a.indices 131041)
    (apart : a.indices 131042+a.indices 131040*a.indices 131041≤a.indices 131043) :
    ∃ t f,execute columnCode t a=some f ∧ Halted columnCode f ∧ t≤15*a.indices 131040+1 ∧
      f.registers 131040=(∑ i∈Finset.range (a.indices 131040),(matrixCell a i+a.registers 131042)*a.registers 131041^i) ∧
      (∀ i<a.indices 131040,f.memory (a.indices 131043+i)=a.memory (a.indices 131043+i)+a.registers 131042*matrixCell a i) ∧
      (∀ x,(x<a.indices 131043 ∨ a.indices 131043+a.indices 131040≤x) → f.memory x=a.memory x) ∧
      (∀ i,i≠131046 → i≠131056 → i≠131057 → f.indices i=a.indices i) ∧
      (∀ i,i≠131040 → i≠131056 → i≠131057 → i≠131058 → f.registers i=a.registers i) := by
  let inv:=fun j s=>ColumnInv a s j
  have off (s : MachineState) (h : inv 0 s) : ¬s.indices 131048<s.indices 131046 := by
    change ColumnInv a s 0 at h
    rw [h.count];omega
  have advance (j : ℕ) (s : MachineState) (h : inv (j+1) s) :
      s.indices 131048<s.indices 131046 ∧ ∃ t f,execute cell t {s with pc:=0}=some f ∧ Halted cell f ∧
      t≤13 ∧ inv j f := by
    change ColumnInv a s (j+1) at h
    have z:=(h.indices 131048 (by decide) (by decide) (by decide)).trans zero
    obtain ⟨ex,halt,_⟩:=cell_correct {s with pc:=0} rfl
    refine ⟨by rw [z,h.count];omega,13,_,ex,halt,le_rfl,column_step h one col apart⟩
  obtain ⟨t,f,ex,halt,ct,done⟩:=Scan.loop inv off advance (a.indices 131040) a (column_start a full start)
  have st : {a with pc:=0}=a:=by cases a;simp_all
  rw [st] at ex
  refine ⟨_,_,ex,halt,by omega,?_,?_,?_,done.indices,done.registers⟩
  · simpa only [packedSuffix,suffixSum,Nat.sub_zero,Nat.zero_add] using done.sum
  · exact fun i hi=>done.used i (Nat.zero_le _) hi
  · intro x hx;exact done.preserve x (by simpa only [Nat.add_zero] using hx)

end NLARootBatch.Packed.Prepare
end
