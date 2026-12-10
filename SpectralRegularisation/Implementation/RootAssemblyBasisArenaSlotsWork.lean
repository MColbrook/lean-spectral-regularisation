module


public import Mathlib.Tactic.Ring

@[expose] public section


noncomputable section
section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite

/-- Each square array has room for both real lanes and for the vector margin
required by the retained-column gather. -/
def pitch (n:ℕ):=2*(n*n)+2*n
def slot (base n k:ℕ):=base+k*pitch n

theorem slot_next (base n k:ℕ) : slot base n (k+1)=slot base n k+pitch n:=by
  simp [slot,Nat.add_mul,Nat.add_assoc]

theorem slot_room (base n i j:ℕ) (later:i<j):
    slot base n i+2*n+2*(n*n)≤slot base n j:=by
  have bound:=Nat.mul_le_mul_right (pitch n) (show i+1≤j from later)
  rw [Nat.add_mul,one_mul] at bound
  dsimp [slot]
  dsimp [pitch] at *
  omega

theorem slot_after_products (base n j:ℕ) (two:2≤j):
    base+4*(n*n)+2*n≤slot base n j:=by
  have bound:=Nat.mul_le_mul_right (pitch n) two
  dsimp [slot,pitch] at *
  omega

theorem slot_frame (base n i j:ℕ) (different:i≠j) (offset:ℕ) (inside:offset<2*(n*n)) :
    slot base n i+offset<slot base n j ∨ slot base n j+2*(n*n)≤slot base n i+offset:=by
  rcases Nat.lt_or_gt_of_ne different with h|h
  · have room:=slot_room base n i j h
    omega
  · have room:=slot_room base n j i h
    omega

end NLARootAssemblyBasisWrite
end

end
