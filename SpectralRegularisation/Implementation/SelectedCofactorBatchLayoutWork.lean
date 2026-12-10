module

public import SpectralRegularisation.Implementation.AdjugateVectorLayoutWork
public import SpectralRegularisation.Implementation.GeneralRectangularProductWordsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchLayout
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAAdjugateVectorLayout

def matrixBase (k table node : ℕ) : ℕ := table+2*node*k*k

def rowBase (k output node : ℕ) : ℕ := output+2*node*k

def workBase (count k output : ℕ) : ℕ := output+2*count*k

def finalEnd (count k output : ℕ) : ℕ := vectorEnd k (workBase count k output)

def selectedBase (column : Bool) (k output : ℕ) : ℕ :=
  if column then rightBase k output else leftBase k output

theorem vectorEnd_size (k output : ℕ) :
    vectorEnd k output=output+2*k*k+4*((k-1)*(k-1))+4*k := by
  unfold vectorEnd leftBase rightBase
  rw [NLAAdjugateLayout.workspace_size]
  omega

theorem workBase_ge (count k output : ℕ) : output≤ workBase count k output := by
  unfold workBase
  omega

theorem finalEnd_ge_work (count k output : ℕ) :
    workBase count k output≤ finalEnd count k output := by
  unfold finalEnd
  rw [vectorEnd_size]
  omega

theorem finalEnd_ge_output (count k output : ℕ) : output≤ finalEnd count k output :=
  (workBase_ge count k output).trans (finalEnd_ge_work count k output)

theorem matrix_before_output (count k table output node : ℕ)
    (hSep : table+2*count*k*k≤ output) (hNode : node<count) :
    matrixBase k table node+2*k*k≤ output := by
  have h:=Nat.mul_le_mul_right (2*k*k) (Nat.succ_le_of_lt hNode)
  unfold matrixBase
  nlinarith only [h,hSep]

theorem row_end_before_work (count k output node : ℕ) (hNode : node<count) :
    rowBase k output node+2*k≤ workBase count k output := by
  have h:=Nat.mul_le_mul_right (2*k) (Nat.succ_le_of_lt hNode)
  unfold rowBase workBase
  nlinarith only [h]

theorem selectedBase_ge (column : Bool) (k output : ℕ) :
    output≤ selectedBase column k output := by
  have h:=adjugate_before_right k output
  cases column <;> simp only [selectedBase,Bool.false_eq_true,↓reduceIte]
  · unfold leftBase
    omega
  · omega

theorem selected_end_before_final (column : Bool) (k output : ℕ) :
    selectedBase column k output+2*k≤ vectorEnd k output := by
  cases column <;> simp only [selectedBase,Bool.false_eq_true,↓reduceIte]
  · rfl
  · unfold vectorEnd leftBase
    omega

theorem copy_separate (column : Bool) (count k output node : ℕ)
    (hNode : node<count) :
    rowBase k output node+1*(2*k)≤ selectedBase column k (workBase count k output) := by
  have h:=row_end_before_work count k output node hNode
  have hs:=selectedBase_ge column k (workBase count k output)
  omega

theorem rowBase_ge (k output node : ℕ) : output≤ rowBase k output node := by
  unfold rowBase
  omega

theorem block_address (k table node row col z : ℕ) :
    matrixBase k table node+2*(row*k+col)+z=
      table+2*((node*k+row)*k+col)+z := by
  unfold matrixBase
  ring

theorem read_block (memory : ℕ→ℝ) (k table node row col : ℕ) :
    readComplex memory (matrixBase k table node) (row*k+col)=
      readComplex memory table ((node*k+row)*k+col) := by
  apply Complex.ext <;> simp only [readComplex,matrixBase] <;> congr 1 <;> ring

end NLASelectedCofactorBatchLayout
