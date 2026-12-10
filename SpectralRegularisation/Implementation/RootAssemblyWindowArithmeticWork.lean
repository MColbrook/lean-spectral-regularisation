module


public import Mathlib.Tactic.Ring

@[expose] public section


noncomputable section
section
set_option autoImplicit false
namespace NLARootAssemblyRowCopyFrame

/-- A component of a matrix entry outside the copied square misses both
real words of every copied entry. Matrix addresses are ordinary row-major
addresses, and the window can occur at either end of the parent matrix. -/
theorem outside_window {n k r₀ c₀ : ℕ} (width : c₀+k≤n) (i j : Fin n) (lane : ℕ) (hlane : lane<2)
    (skip : i.val<r₀ ∨ r₀+k≤i.val ∨ j.val<c₀ ∨ c₀+k≤j.val) (r : ℕ) (hr : r<k) :
    2*(i.val*n+j.val)+lane < 2*(r₀*n+c₀)+r*(2*n) ∨
      2*(r₀*n+c₀)+r*(2*n)+2*k ≤ 2*(i.val*n+j.val)+lane := by
  rw [show 2*(r₀*n+c₀)+r*(2*n)=2*((r₀+r)*n+c₀) by ring]
  have column := j.isLt
  rcases lt_trichotomy i.val (r₀+r) with before | same | later
  · have rowend := Nat.mul_le_mul_right n (show i.val+1≤r₀+r by omega)
    rw [Nat.add_mul,one_mul] at rowend
    omega
  · rw [same] at skip ⊢
    omega
  · have rowend := Nat.mul_le_mul_right n (show (r₀+r)+1≤i.val by omega)
    rw [Nat.add_mul,one_mul] at rowend
    omega

/-- Relative to a copied entry the destination cursor has exactly the
same real/imaginary lane as its parent row-major address. -/
theorem inside_window (n r₀ c₀ r c lane : ℕ) :
    2*((r₀+r)*n+(c₀+c))+lane=2*(r₀*n+c₀)+r*(2*n)+(2*c+lane) := by ring

end NLARootAssemblyRowCopyFrame
end

end
