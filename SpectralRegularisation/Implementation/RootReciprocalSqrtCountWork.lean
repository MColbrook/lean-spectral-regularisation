module

public import SpectralRegularisation

@[expose] public section

/-! The Newton iteration count uses the existing natural ceiling-logarithm.
This definition specifies a count. Its actual computation is a separate
existing-opcode program composition, with its own clock. -/
noncomputable section
set_option autoImplicit false
namespace NLARootReciprocalSqrt

def iterationCount (bits : ℕ) : ℕ := Nat.clog 2 (bits+1)+2

theorem iterationCount_sufficient (bits : ℕ) : 4*bits ≤ 2^(iterationCount bits) := by
  have hb : bits+1 ≤ 2^(Nat.clog 2 (bits+1)) := Nat.le_pow_clog (by decide) (bits+1)
  calc
    4*bits ≤ 4*(bits+1) := Nat.mul_le_mul_left 4 (by omega)
    _ ≤ 4*2^(Nat.clog 2 (bits+1)) := Nat.mul_le_mul_left 4 hb
    _ = 2^(iterationCount bits) := by
      unfold iterationCount
      rw [pow_add]
      norm_num
      ring

end NLARootReciprocalSqrt
end
