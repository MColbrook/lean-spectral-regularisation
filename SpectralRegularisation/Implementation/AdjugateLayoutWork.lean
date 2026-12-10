module

public import SpectralRegularisation

@[expose] public section

namespace NLAAdjugateLayout

def minorBase (k output : ℕ) : ℕ := output+2*k*k

def determinantBase (k output : ℕ) : ℕ := minorBase k output+2*((k-1)*(k-1))

def workspaceEnd (k output : ℕ) : ℕ := determinantBase k output+2*((k-1)*(k-1))

def cofactorBudget (k : ℕ) : ℕ :=
 k*k*(100*(k+1)^2+200*k^3+100)+100*(k+1)^2+100

theorem persistent_before_minor (k output : ℕ) : output+2*k*k=minorBase k output := rfl

theorem minor_before_determinant (k output : ℕ) :
 minorBase k output+2*((k-1)*(k-1))=determinantBase k output := rfl

theorem determinant_before_end (k output : ℕ) :
 determinantBase k output+2*((k-1)*(k-1))=workspaceEnd k output := rfl

theorem source_before_minor (k source output : ℕ) (h : source+2*k*k ≤ output) :
 source+2*k*k ≤ minorBase k output := by unfold minorBase;omega

theorem workspace_size (k output : ℕ) :
 workspaceEnd k output=output+2*k*k+4*((k-1)*(k-1)) := by
 unfold workspaceEnd determinantBase minorBase
 omega

theorem cofactorBudget_le_fifth (k : ℕ) : cofactorBudget k ≤ 1000*(k+1)^5 := by
 unfold cofactorBudget
 nlinarith only [Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^3),Nat.zero_le (k^4),Nat.zero_le (k^5)]

end NLAAdjugateLayout
