module

public import SpectralRegularisation.Implementation.RootSeedClippingExecutionWork
public import SpectralRegularisation.Implementation.RootSeedClippingWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedClippingMachine
open DeterministicSpectralRegularisation NLARootSeedHessenbergPair NLARootSeedClipping

def writeCell (memory : ℕ → ℝ) (address : ℕ) (z : ℂ) : ℕ → ℝ :=
  Function.update (Function.update memory address z.re) (address+1) z.im

theorem writeCell_self (memory : ℕ → ℝ) (address : ℕ) : writeCell memory address (cellAt memory address)=memory := by
  funext b
  have h01 : address ≠ address+1:=by omega
  have h10 : address+1 ≠ address:=by omega
  by_cases h0 : b=address
  · subst b
    simp [writeCell,cellAt,Function.update_apply,h01,h10]
  · by_cases h1 : b=address+1
    · subst b
      simp [writeCell,cellAt,Function.update_apply,h01,h10]
    · simp [writeCell,cellAt,Function.update_apply,h0,h1]

theorem matrix_flat_injective {n : ℕ} (row col i j : Fin n)
    (he : n*row.val+col.val=n*i.val+j.val) : row=i ∧ col=j := by
  have hc:=col.isLt
  have hj:=j.isLt
  have hr : row.val=i.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have hm:=Nat.mul_le_mul_left n (Nat.succ_le_of_lt hlt)
      have hm' : n*row.val+n ≤ n*i.val:=by simpa only [Nat.mul_succ] using hm
      omega
    · have hm:=Nat.mul_le_mul_left n (Nat.succ_le_of_lt hgt)
      have hm' : n*i.val+n ≤ n*row.val:=by simpa only [Nat.mul_succ] using hm
      omega
  refine ⟨Fin.ext hr,Fin.ext ?_⟩
  rw [hr] at he
  omega

theorem matrixWords_writeCell {n : ℕ} (memory : ℕ → ℝ) (base : ℕ)
    (i j row col : Fin n) (z : ℂ) :
    matrixWords (writeCell memory (base+2*(n*i.val+j.val)) z) base n row col=
      if row=i ∧ col=j then z else matrixWords memory base n row col := by
  by_cases heq : row=i ∧ col=j
  · obtain ⟨hri,hcj⟩:=heq
    subst row
    subst col
    have h01 : base+2*(n*i.val+j.val) ≠ base+2*(n*i.val+j.val)+1:=by omega
    apply Complex.ext  <;> simp [matrixWords,NLARootComplexPairMix.cell,writeCell,Function.update_apply,h01]
  · have hFlat : n*row.val+col.val ≠ n*i.val+j.val := by
      intro he
      exact heq (matrix_flat_injective row col i j he)
    have h00 : base+2*(n*row.val+col.val) ≠ base+2*(n*i.val+j.val):=by omega
    have h01 : base+2*(n*row.val+col.val) ≠ base+2*(n*i.val+j.val)+1:=by omega
    have h10 : base+2*(n*row.val+col.val)+1 ≠ base+2*(n*i.val+j.val):=by omega
    have h11 : base+2*(n*row.val+col.val)+1 ≠ base+2*(n*i.val+j.val)+1:=by omega
    rw [if_neg heq]
    apply Complex.ext  <;>
      simp [matrixWords,NLARootComplexPairMix.cell,writeCell,Function.update_apply,h00,h01,h10,h11,hFlat]

theorem clipWrite_eq_writeCell (memory : ℕ → ℝ) (address : ℕ) (eta : ℝ) :
    clipWrite memory address eta=writeCell memory address (clipValue eta (cellAt memory address)) := by
  by_cases hc : Complex.normSq (cellAt memory address) < eta^2
  · simp [clipWrite,clipValue,hc,writeCell]
  · rw [clipWrite,if_neg hc,clipValue,if_neg hc,writeCell_self]

theorem matrixWords_clipWrite {n : ℕ} (memory : ℕ → ℝ) (base : ℕ) (eta : ℝ)
    (i j row col : Fin n) :
    matrixWords (clipWrite memory (base+2*(n*i.val+j.val)) eta) base n row col=
      if row=i ∧ col=j then clipValue eta (matrixWords memory base n i j) else matrixWords memory base n row col := by
  rw [clipWrite_eq_writeCell,matrixWords_writeCell]
  rfl

end NLARootSeedClippingMachine
end
