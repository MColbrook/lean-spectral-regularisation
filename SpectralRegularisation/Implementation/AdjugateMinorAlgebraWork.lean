module

public import SpectralRegularisation

@[expose] public section

namespace NLAAdjugateMinorAlgebra
open DeterministicSpectralRegularisation

def readComplex (memory : ℕ→ℝ) (base index : ℕ) : ℂ :=
 ⟨memory (base+2*index),memory (base+2*index+1)⟩

def skipIndex (deleted index : ℕ) : ℕ := if index<deleted then index else index+1

def matrixWords (memory : ℕ→ℝ) (base k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
 fun i j=>readComplex memory base (i.val*k+j.val)

def minorWords (memory : ℕ→ℝ) (base p deletedRow deletedCol : ℕ) :
 Matrix (Fin p) (Fin p) ℂ := fun i j=>
 readComplex memory base
  (skipIndex deletedRow i.val*(p+1)+skipIndex deletedCol j.val)

theorem skipIndex_lt {p deleted index : ℕ} (hd : deleted<p+1) (hi : index<p) :
 skipIndex deleted index<p+1 := by
 unfold skipIndex
 split_ifs <;> omega

theorem skipIndex_eq_succAbove (p : ℕ) (deleted : Fin (p+1)) (index : Fin p) :
 skipIndex deleted.val index.val=(deleted.succAbove index).val := by
 by_cases h : index.val<deleted.val
 · simp [skipIndex,Fin.succAbove,Fin.lt_def,h]
 · simp [skipIndex,Fin.succAbove,Fin.lt_def,h]

theorem minorWords_eq_submatrix (memory : ℕ→ℝ) (base p : ℕ)
 (deletedRow deletedCol : Fin (p+1)) :
 minorWords memory base p deletedRow.val deletedCol.val=
 (matrixWords memory base (p+1)).submatrix deletedRow.succAbove deletedCol.succAbove := by
 ext i j
 simp [minorWords,matrixWords,Matrix.submatrix_apply,skipIndex_eq_succAbove]

theorem adjugate_entry (memory : ℕ→ℝ) (base p : ℕ) (i j : Fin (p+1)) :
 (matrixWords memory base (p+1)).adjugate i j=
 (-1:ℂ)^(j.val+i.val)*(minorWords memory base p j.val i.val).det := by
 rw [minorWords_eq_submatrix]
 exact Matrix.adjugate_fin_succ_eq_det_submatrix _ i j

theorem empty_adjugate (memory : ℕ→ℝ) (base : ℕ) :
 (matrixWords memory base 0).adjugate=0 := Matrix.adjugate_fin_zero _

theorem singleton_adjugate (memory : ℕ→ℝ) (base : ℕ) :
 (matrixWords memory base 1).adjugate=1 := Matrix.adjugate_fin_one _

end NLAAdjugateMinorAlgebra
