module

public import SpectralRegularisation.Implementation.RootSeedClippingGeometryWork
public import SpectralRegularisation.Implementation.RootSeedClippingFrameWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedClippingMachine
open DeterministicSpectralRegularisation NLARootSeedHessenbergPair NLARootSeedClipping

def clippedPrefix {n : ℕ} (H : CMatrix n) (eta : ℝ) (k : ℕ) : CMatrix n :=
  fun row col => if row.val=col.val+1 ∧ col.val < k then clipValue eta (H row col) else H row col

theorem matrixWords_clipFold (memory : ℕ → ℝ) (base n : ℕ) (eta : ℝ) (k : ℕ) (hk : k ≤ n-1) :
    matrixWords (clipFold memory base n eta k) base n=clippedPrefix (matrixWords memory base n) eta k := by
  induction k with
  | zero =>
    ext row col
    simp [clipFold,clippedPrefix]
  | succ k ih =>
    have hrow : k+1 < n:=by omega
    let i : Fin n:=⟨k+1,hrow⟩
    let j : Fin n:=⟨k,by omega⟩
    have hAddress : base+2*n+k*(2*n+2)=base+2*(n*i.val+j.val) := by dsimp [i,j];ring
    have hOld:=ih (by omega)
    ext row col
    rw [clipFold,hAddress,matrixWords_clipWrite,hOld]
    by_cases heq : row=i ∧ col=j
    · obtain ⟨hri,hcj⟩:=heq
      subst row
      subst col
      simp [clippedPrefix,i,j]
    · rw [if_neg heq]
      have hneq : ¬(row.val=col.val+1 ∧ col.val=k) := by
        intro h
        apply heq
        exact ⟨Fin.ext (by dsimp [i];omega),Fin.ext h.2⟩
      by_cases hsub : row.val=col.val+1
      · have hc : col.val ≠ k:=by intro he;exact hneq ⟨hsub,he⟩
        have hiff : col.val < k+1 ↔ col.val < k:=by omega
        simp [clippedPrefix,hsub,hiff]
      · simp [clippedPrefix,hsub]

theorem clippedPrefix_full {n : ℕ} (H : CMatrix n) (eta : ℝ) : clippedPrefix H eta (n-1)=clippedH H eta := by
  ext row col
  by_cases hsub : row.val=col.val+1
  · have hc : col.val < n-1:=by have h:=row.isLt;omega
    rw [clippedH_on_subdiagonal H eta row col hsub]
    simp [clippedPrefix,hsub,hc]
  · rw [clippedH_outside H eta row col hsub]
    simp [clippedPrefix,hsub]

theorem clipProgram_matrix_correct (s : MachineState) (hpc : s.pc=0) :
    ∃t f, execute clipProgram t s=some f ∧ Halted clipProgram f ∧ t ≤ 13*s.indices 0+11 ∧
      Output s f ∧ matrixWords f.memory (s.indices 15) (s.indices 0)=
        clippedH (matrixWords s.memory (s.indices 15) (s.indices 0)) (s.registers 88) := by
  obtain ⟨t,f,he,hh,ht,ho⟩:=clipProgram_correct s hpc
  refine ⟨t,f,he,hh,ht,ho,?_⟩
  rw [ho.memory,matrixWords_clipFold _ _ _ _ _ (by omega),clippedPrefix_full]

end NLARootSeedClippingMachine
end
