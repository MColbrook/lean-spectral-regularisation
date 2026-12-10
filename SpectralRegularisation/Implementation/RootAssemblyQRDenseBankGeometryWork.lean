module

public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR

/-- All persistent factor columns use column-major complex storage. -/
def denseOffset (n col row:ℕ):ℕ:=2*(col*n+row)
def denseSize (n:ℕ):ℕ:=2*(n*n)
def denseStart (base n col:ℕ):ℕ:=base+2*(col*n)

theorem dense_cell_end {n col row:ℕ} (cc:col<n) (rr:row<n):
    denseOffset n col row+2≤denseSize n:=by
  have t:(col+1)*n≤n*n:=Nat.mul_le_mul_right n cc
  unfold denseOffset denseSize
  rw [Nat.add_mul,one_mul] at t
  omega

theorem dense_column_end {n col:ℕ} (cc:col<n) (base:ℕ):
    denseStart base n col+2*n≤base+denseSize n:=by
  have t:(col+1)*n≤n*n:=Nat.mul_le_mul_right n cc
  unfold denseStart denseSize
  rw [Nat.add_mul,one_mul] at t
  omega

theorem dense_earlier {n first second:ℕ} (lt:first<second) (base:ℕ):
    denseStart base n first+2*n≤denseStart base n second:=by
  have t:(first+1)*n≤second*n:=Nat.mul_le_mul_right n lt
  unfold denseStart
  rw [Nat.add_mul,one_mul] at t
  omega

theorem dense_word_address (base n col row:ℕ):
    base+denseOffset n col row=denseStart base n col+2*row:=by unfold denseOffset denseStart;omega
end NLARootMixedQR
end
