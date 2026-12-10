module

public import SpectralRegularisation.Implementation.AdjugateLayoutWork

@[expose] public section

namespace NLAAdjugateVectorLayout
open NLAAdjugateLayout

def rightBase (k output : ℕ) : ℕ := workspaceEnd k output

def leftBase (k output : ℕ) : ℕ := rightBase k output+2*k

def vectorEnd (k output : ℕ) : ℕ := leftBase k output+2*k

def columnSource (output col : ℕ) : ℕ := output+2*col

def rowSource (k output row : ℕ) : ℕ := output+2*row*k

theorem adjugate_before_right (k output : ℕ) :
 output+2*k*k ≤ rightBase k output := by
 unfold rightBase
 rw [workspace_size]
 omega

theorem column_coarse_separated (k output col : ℕ) (hk : 0<k) (hc : col<k) :
 columnSource output col+k*(2*k) ≤ rightBase k output := by
 unfold columnSource rightBase
 rw [workspace_size]
 have hkm : k=k-1+1 := by omega
 have hc' : col ≤ k-1 := by omega
 have hs : 2*(k-1) ≤ 4*((k-1)*(k-1)) := by
  by_cases h : k-1=0
  · simp [h]
  · have hp : 1≤k-1 := by omega
    nlinarith
 nlinarith

theorem row_coarse_separated (k output row : ℕ) (hr : row<k) :
 rowSource k output row+1*(2*k) ≤ leftBase k output := by
 have hm : (row+1)*k ≤ k*k := Nat.mul_le_mul_right k (by omega)
 have h:=adjugate_before_right k output
 unfold rowSource leftBase
 nlinarith

theorem vector_order (k output : ℕ) :
 rightBase k output+2*k=leftBase k output ∧
 leftBase k output+2*k=vectorEnd k output := ⟨rfl,rfl⟩

theorem column_address (k output col i z : ℕ) :
 columnSource output col+i*(2*k)+z=output+2*(i*k+col)+z := by
 unfold columnSource
 ring

theorem row_address (k output row z : ℕ) :
 rowSource k output row+z=output+2*(row*k)+z := by
 unfold rowSource
 ring

end NLAAdjugateVectorLayout
