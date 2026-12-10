module

public import SpectralRegularisation.Implementation.AdjugateMinorAlgebraWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantRootDraftWork

@[expose] public section

namespace NLAAdjugateAlgebra
open NLAAdjugateMinorAlgebra

theorem determinantSource_eq (memory : ℕ → ℝ) (base k : ℕ) :
 NLAExactPivotDeterminantDraft.sourceMatrix k base memory=matrixWords memory base k := rfl

theorem cofactor_entry (memory : ℕ → ℝ) (base k : ℕ) (hk : 0<k) (i j : Fin k) :
 (matrixWords memory base k).adjugate i j=
 (-1:ℂ)^(j.val+i.val)*(minorWords memory base (k-1) j.val i.val).det := by
 cases k with
 | zero => omega
 | succ p =>
  have hSub : p+1-1=p := by omega
  change (matrixWords memory base (p+1)).adjugate i j=
   (-1:ℂ)^(j.val+i.val)*(minorWords memory base (p+1-1) j.val i.val).det
  rw [hSub]
  exact adjugate_entry memory base p i j

theorem complex_sign (row col : ℕ) :
 (((-1:ℝ)^(row+col) : ℝ):ℂ)=(-1:ℂ)^(col+row) := by
 simp [Nat.add_comm]

theorem signed_value (row col : ℕ) (x y : ℝ) :
 (⟨x*((-1:ℝ)^(row+col)),y*((-1:ℝ)^(row+col))⟩:ℂ)=
 (-1:ℂ)^(col+row)*(⟨x,y⟩:ℂ) := by
 have h : ∀ a : ℝ,(⟨x*a,y*a⟩:ℂ)=(a:ℂ)*(⟨x,y⟩:ℂ) := by
  intro a
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,mul_comm]
 calc
  _=((((-1:ℝ)^(row+col):ℝ):ℂ))*(⟨x,y⟩:ℂ) := h _
  _=_ := by rw [complex_sign]

theorem row_sign_next (row : ℕ) : -((-1:ℝ)^row)=(-1:ℝ)^(row+1) := by simp [pow_succ]

theorem column_sign_next (row col : ℕ) :
 -((-1:ℝ)^(row+col))=(-1:ℝ)^(row+(col+1)) := by
 have hE : row+(col+1)=(row+col)+1 := by omega
 rw [hE]
 exact row_sign_next (row+col)

end NLAAdjugateAlgebra
