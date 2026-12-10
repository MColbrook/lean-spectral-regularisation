module

public import SpectralRegularisation.Implementation.RootBatchBudgetedOrdinaryGrowingSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open NLARootBatch.Log
theorem next_root_pointer_budget (n h bank F F' : ℕ) (live : recordBase n bank h ≤ F')
    (small : h ≤ n) (front : F' ≤ F+500*(n+1)*(h+1)) :
    let arena:=arenaOf n h bank F' live
    arena.R+2*n*h+146*(n+1)≤F+1000*(n+1)*(h+1) := by
  intro arena
  have exactEnd:=pencil_workspace n h bank F' live
  change arena.R+2*n*h=F'+2+4*n+2*h+2*h^2+6*n*h at exactEnd
  rw [exactEnd]
  have hh:h*h≤n*h:=Nat.mul_le_mul_right h small
  nlinarith only [front,hh,Nat.zero_le n,Nat.zero_le h,Nat.zero_le (n*h)]
end NLARootBatch.Log.Pack
end
