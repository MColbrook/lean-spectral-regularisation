module

public import SpectralRegularisation.Implementation.RootBatchQRAllocatePlaneSetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
def qrSlice (adj imag extra : Bool):ℕ:=qrTableOffset adj imag (if extra then adj else !adj)
def qrSlicePort (adj imag extra : Bool):ℕ:=if extra then qrExtra adj imag else qrActive adj imag
theorem qr_slice_port (adj imag e : Bool):qrSlicePort adj imag e=qrTablePort adj imag (if e then adj else !adj):=by
  cases adj <;> cases imag <;> cases e <;> rfl
theorem qr_slice_lt (adj imag e : Bool):qrSlice adj imag e<8:=by cases adj <;> cases imag <;> cases e <;> decide
theorem qr_slice_injective {a i e c k t : Bool} (h : qrSlice a i e=qrSlice c k t) : a=c ∧ i=k ∧ e=t:=by
  revert h;cases a <;> cases i <;> cases e <;> cases c <;> cases k <;> cases t <;> decide
structure QRPlanePlacement (a : MachineState) (N B : ℕ) : Prop where
  pointers : ∀ adj imag ex,a.indices (qrSlicePort adj imag ex)=B+qrSlice adj imag ex*N
  room : B+8*N≤a.indices 31
theorem QRPlanePlacement.span {a : MachineState} {N B : ℕ} (h : QRPlanePlacement a N B) (x y z : Bool) :
    a.indices (qrSlicePort x y z)+N≤B+8*N:=by
  rw [h.pointers]
  have lim:=Nat.mul_le_mul_right N (show qrSlice x y z+1≤8 from qr_slice_lt ..)
  rw [Nat.add_mul,one_mul] at lim;omega
theorem QRPlanePlacement.apart {a : MachineState} {N B : ℕ} (h : QRPlanePlacement a N B) {x y z x' y' z' : Bool}
    (ne : ¬(x=x' ∧ y=y' ∧ z=z')) :
    a.indices (qrSlicePort x y z)+N≤a.indices (qrSlicePort x' y' z') ∨
    a.indices (qrSlicePort x' y' z')+N≤a.indices (qrSlicePort x y z):=by
  rw [h.pointers,h.pointers]
  have dif : qrSlice x y z≠qrSlice x' y' z':=fun eq=>ne (qr_slice_injective eq)
  rcases lt_or_gt_of_ne dif with l|g
  · have sep:=Nat.mul_le_mul_right N (show qrSlice x y z+1≤qrSlice x' y' z' from l)
    rw [Nat.add_mul,one_mul] at sep;left;omega
  · have sep:=Nat.mul_le_mul_right N (show qrSlice x' y' z'+1≤qrSlice x y z from g)
    rw [Nat.add_mul,one_mul] at sep;right;omega
end NLARootBatch.Packed
end
