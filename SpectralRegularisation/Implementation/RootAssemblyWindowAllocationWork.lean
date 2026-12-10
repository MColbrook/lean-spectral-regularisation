module


public import SpectralRegularisation.Implementation.RootAssemblyWindowWordsWork

@[expose] public section


noncomputable section
section
set_option autoImplicit false
namespace NLARootAssemblyRowCopyFrame

/-- A source word of the copied square lies before its allocation limit,
including the imaginary component of the last entry. -/
theorem source_lane_lt {k stride : ℕ} (width : k≤stride) (r c lane : ℕ)
    (hr:r<k) (hc:c<k) (hlane:lane<2) : 2*(r*stride+c)+lane<k*(2*stride) := by
  have stop:=Nat.mul_le_mul_right stride (show r+1≤k by omega)
  rw [Nat.add_mul,one_mul] at stop
  rw [show k*(2*stride)=2*(k*stride) by ring]
  omega

/-- No row of the placed square overwrites an address outside its full
parent matrix. This frame covers previously stored spectra and operands. -/
theorem allocation_frame {n k r₀ c₀ dest q : ℕ} (height:r₀+k≤n) (width:c₀+k≤n)
    (safe : q<dest ∨ dest+2*(n*n)≤q) (r : ℕ) (hr:r<k) :
    q<dest+2*(r₀*n+c₀)+r*(2*n) ∨ dest+2*(r₀*n+c₀)+r*(2*n)+2*k≤q := by
  rw [show dest+2*(r₀*n+c₀)+r*(2*n)=dest+2*((r₀+r)*n+c₀) by ring]
  have stop:=Nat.mul_le_mul_right n (show (r₀+r)+1≤n by omega)
  rw [Nat.add_mul,one_mul] at stop
  omega

end NLARootAssemblyRowCopyFrame
end

end
