module

public import SpectralRegularisation.Implementation.PositivePowerBisectionMachineWork
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation

def dividedPrefix (mem:ℕ→ℝ) (src dst k:ℕ) (d:ℝ) (a:ℕ):ℝ:=
  if dst≤a ∧ a<dst+k then mem (src+(a-dst))/d else mem a

theorem divided_prefix_zero (m:ℕ→ℝ) (src dst:ℕ) (d:ℝ):dividedPrefix m src dst 0 d=m:=by
  funext a
  simp [dividedPrefix]

theorem divided_prefix_succ (m:ℕ→ℝ) (src dst k:ℕ) (d:ℝ):
    Function.update (dividedPrefix m src dst k d) (dst+k) (m (src+k)/d)=dividedPrefix m src dst (k+1) d:=by
  funext a
  by_cases hit:a=dst+k
  · subst a
    simp [dividedPrefix]
  · rw [Function.update_of_ne hit]
    unfold dividedPrefix
    have same:(dst≤a ∧ a<dst+k) ↔ (dst≤a ∧ a<dst+(k+1)):=by omega
    by_cases inside : dst≤a ∧ a<dst+k
    · simp [inside,same.mp inside]
    · exact (if_neg inside).trans (if_neg (mt same.mpr inside)).symm

theorem divided_prefix_in (m:ℕ→ℝ) (src dst k i:ℕ) (d:ℝ) (hi:i<k):
    dividedPrefix m src dst k d (dst+i)=m (src+i)/d:=by
  simp [dividedPrefix,hi]

theorem divided_prefix_out (m:ℕ→ℝ) (src dst k a:ℕ) (d:ℝ) (out:a<dst ∨ dst+k≤a):
    dividedPrefix m src dst k d a=m a:=by simp [dividedPrefix,show ¬(dst≤a ∧ a<dst+k) by omega]

end NLARootMixedQR
end
