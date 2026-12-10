module

public import SpectralRegularisation.Implementation.SelectedCofactorBatchProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchRuntime
open NLASelectedCofactorBatchProgram

theorem size_le_power (k : ℕ) : k+1≤(k+1)^5 := by
  have hp : 0<(k+1)^4 := by positivity
  calc
    k+1=(k+1)*1 := by ring
    _≤(k+1)*(k+1)^4 := Nat.mul_le_mul_left _ (by omega)
    _=(k+1)^5 := by ring

theorem roundClock_bound (k : ℕ) : roundClock k≤2076*(k+1)^5 := by
  have hp:=size_le_power k
  unfold roundClock
  omega

theorem clock_bound (count k : ℕ) : clock count k≤2200*(count+1)*(k+1)^5 := by
  have hp:=size_le_power k
  have hr:=roundClock_bound k
  unfold clock
  calc
    count*roundClock k+40≤count*(2076*(k+1)^5)+40*(k+1)^5 :=
      Nat.add_le_add (Nat.mul_le_mul_left count hr) (by omega)
    _≤2200*(count+1)*(k+1)^5 := by nlinarith

end NLASelectedCofactorBatchRuntime
