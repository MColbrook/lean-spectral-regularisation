module

public import SpectralRegularisation.Implementation.RootBatchQRPhysicalProductWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLANodewiseQuotient
open scoped Matrix.Norms.L2Operator
theorem qr_amp_of_norm {a : MachineState} {N w b ptr : ℕ} (n1 : 1≤N) (small : ‖qrWords a ptr w‖≤4) :
    ∀ k,k<w → ‖complexWord a.memory (ptr+2*k)‖≤16*(N:ℝ)*groupScale (8*b):=by
  intro k hk
  have coord : ‖(qrWords a ptr w) ⟨k,hk⟩‖≤‖qrWords a ptr w‖:=PiLp.norm_apply_le (qrWords a ptr w) ⟨k,hk⟩
  have nr : (1:ℝ)≤N:=by exact_mod_cast n1
  have two : 1≤groupScale (8*b):=by unfold groupScale;exact_mod_cast (Nat.one_le_two_pow (n:=8*b))
  refine (coord.trans small).trans ?_
  calc (4:ℝ) ≤ 16*1*1 := by norm_num
       _ ≤ 16*(N:ℝ)*groupScale (8*b) :=by gcongr
end NLARootBatch.Packed
end
