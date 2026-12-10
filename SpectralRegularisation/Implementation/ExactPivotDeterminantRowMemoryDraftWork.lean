module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantRowGatherDraftWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantContractDraftWork

@[expose] public section

/-! Direct ordinary-memory interpretation of the literal entry body. No matrix-valued opcode
or supplied post-state is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation NLAPolynomialDegree

def entryChanged {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (i c : Fin k) (value : ℂ) :
    Matrix (Fin k) (Fin k) ℂ := fun row col=>if row=i ∧ col=c then value else A row col

theorem rowIndex_injective {k : ℕ} (row col i c : Fin k)
    (h : row.val*k+col.val=i.val*k+c.val) : row=i ∧ col=c := by
  have he : finProdFinEquiv (row,col)=finProdFinEquiv (i,c) := by
    apply Fin.ext
    change col.val+k*row.val=c.val+k*i.val
    simpa [Nat.mul_comm,Nat.add_comm] using h
  have hp : (row,col)=(i,c) := finProdFinEquiv.injective he
  exact ⟨congrArg Prod.fst hp,congrArg Prod.snd hp⟩

theorem readComplex_shift (memory : ℕ→ℝ) (arena index : ℕ) :
    readComplex memory (arena+2*index) 0=readComplex memory arena index := by
  simp [readComplex]

theorem updatedColumn_matrix (k arena : ℕ) (i j c : Fin k) (s : MachineState)
    (hK : s.indices 42603=k) (hI : s.indices 42622=i.val)
    (hJ : s.indices 42620=j.val) (hC : s.indices 42623=c.val)
    (hA : s.indices 42605=arena) (hOne : s.indices 42601=1) (hTwo : s.indices 42602=2) :
    sourceMatrix k arena (updatedColumn s).memory=
      entryChanged (sourceMatrix k arena s.memory) i c
        (sourceMatrix k arena s.memory i c-
          (⟨s.registers 12,s.registers 13⟩:ℂ)*sourceMatrix k arena s.memory j c) := by
  have ha : rowAddress s=arena+2*(i.val*k+c.val) := by
    simp only [rowAddress,hI,hK,hC,hTwo,hA]
    ring
  have hv:=updatedColumn_value s hOne hTwo
  rw [ha,readComplex_shift,hA,hK,hI,hJ,hC] at hv
  ext row col
  by_cases hCell : row=i ∧ col=c
  · rcases hCell with ⟨rfl,rfl⟩
    simpa [sourceMatrix,entryChanged] using hv
  · have hNe : row.val*k+col.val ≠ i.val*k+c.val := by
      intro heq
      exact hCell (rowIndex_injective row col i c heq)
    have hm : readComplex (updatedColumn s).memory arena (row.val*k+col.val)=
        readComplex s.memory arena (row.val*k+col.val) := by
      apply Complex.ext
      · change (updatedColumn s).memory (arena+2*(row.val*k+col.val))=
          s.memory (arena+2*(row.val*k+col.val))
        apply updatedColumn_memory_frame s hOne _ <;> rw [ha] <;> omega
      · change (updatedColumn s).memory (arena+2*(row.val*k+col.val)+1)=
          s.memory (arena+2*(row.val*k+col.val)+1)
        apply updatedColumn_memory_frame s hOne _ <;> rw [ha] <;> omega
    simpa only [sourceMatrix,entryChanged,if_neg hCell] using hm

theorem updatedColumn_outside (k arena : ℕ) (i c : Fin k) (s : MachineState)
    (hK : s.indices 42603=k) (hI : s.indices 42622=i.val) (hC : s.indices 42623=c.val)
    (hA : s.indices 42605=arena) (hOne : s.indices 42601=1) (hTwo : s.indices 42602=2)
    (address : ℕ) (hOutside : address < arena ∨ arena+2*k*k ≤ address) :
    (updatedColumn s).memory address=s.memory address := by
  have hIndex : i.val*k+c.val < k*k := by
    calc
      _ < i.val*k+k := Nat.add_lt_add_left c.isLt _
      _ = (i.val+1)*k := by ring
      _ ≤ k*k := Nat.mul_le_mul_right k i.isLt
  have ha : rowAddress s=arena+2*(i.val*k+c.val) := by
    simp only [rowAddress,hI,hK,hC,hTwo,hA]
    ring
  apply updatedColumn_memory_frame s hOne address
  all_goals
    rw [ha]
    rcases hOutside with hOutside|hOutside <;> nlinarith

end NLAExactPivotDeterminantDraft
