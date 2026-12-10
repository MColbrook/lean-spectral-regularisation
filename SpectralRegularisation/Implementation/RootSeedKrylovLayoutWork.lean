module

public import SpectralRegularisation.Implementation.RootSeedKrylovHeaderWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedKrylovMachine
open DeterministicSpectralRegularisation

theorem Layout.row_end {s : MachineState} (h : Layout s) (j : ℕ) (hj : j < s.indices 0) :
    s.indices 17+2*(s.indices 0*j)+2*s.indices 0 ≤ s.indices 18 := by
  calc
    _=s.indices 17+2*(s.indices 0*(j+1)) := by ring
    _≤ s.indices 17+2*(s.indices 0*s.indices 0) := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by omega))) _
    _≤ _ := h.wx

theorem Layout.h_before_w {s : MachineState} (h : Layout s) :
    s.indices 15+2*(s.indices 0*s.indices 0) ≤ s.indices 17 := by
  have hkw:=h.kw
  have hhk:=h.hk
  omega

theorem Layout.product_sep {s : MachineState} (h : Layout s) :
    s.indices 15+2*s.indices 0*s.indices 0 ≤ s.indices 19 := by
  have hhw:=h.h_before_w
  have hwx:=h.wx
  have hxy:=h.xy
  simpa only [Nat.mul_assoc] using (show s.indices 15+2*(s.indices 0*s.indices 0) ≤ s.indices 19 by omega)

theorem flat_index_lt (N row col : ℕ) (hr : row < N) (hc : col < N) : row*N+col < N*N := by
  calc
    row*N+col < row*N+N := Nat.add_lt_add_left hc _
    _=(row+1)*N := by ring
    _≤ N*N := Nat.mul_le_mul_right N (by omega)

end NLARootSeedKrylovMachine
end
