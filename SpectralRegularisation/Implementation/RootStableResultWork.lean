module

public import SpectralRegularisation.Implementation.RootRecursiveOutputWork

@[expose] public section

/-! Strengthened result contract for a single fixed recursive root program.
The live root array is at the call's original arena and its returned frontier
is exactly the end of that array. Dead scratch beyond this frontier is reusable.
Effective coefficient precision includes the actual degree floor; the weaker
requested precision follows without losing the stronger internal guarantee.
No complete recursive program execution is asserted by this contract. -/
noncomputable section
set_option autoImplicit false
namespace NLARootStableResult
open Polynomial DeterministicSpectralRegularisation NLARootRecursiveOutput

def effectiveRequest (m b : ℕ) : ℕ := max b (m+1)

structure RootCallPost (m b arena : ℕ) (p : ℂ[X]) (initial final : MachineState) : Prop
    extends RootPost m (effectiveRequest m b) arena p initial final where
  output_exact : final.indices 19=arena
  frontier_exact : final.indices 20=arena+2*m
  return_phase : final.indices 33000=initial.indices 33000

theorem half_pow_antitone (b request : ℕ) (h : b ≤ request) :
    (1/2:ℝ)^request ≤ (1/2:ℝ)^b := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
  rw [pow_add]
  have hD : (1/2:ℝ)^d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hD (by positivity : (0:ℝ) ≤ (1/2)^b)

theorem RootCallPost.requested {m b arena : ℕ} {p : ℂ[X]} {initial final : MachineState}
    (h : RootCallPost m b arena p initial final) : RootPost m b arena p initial final := by
  obtain ⟨values,hRead,hError⟩:=h.root_words
  exact ⟨h.count,h.output_lower,h.fresh,
    ⟨values,hRead,hError.trans (half_pow_antitone b (effectiveRequest m b) (Nat.le_max_left _ _))⟩,
    h.stack,h.memory_prefix,h.index_frame,h.real_frame⟩

theorem RootCallPost.pc_transfer {m b arena : ℕ} {p : ℂ[X]} {initial final : MachineState}
    (h : RootCallPost m b arena p initial final) (inputPC outputPC : ℕ) :
    RootCallPost m b arena p {initial with pc:=inputPC} {final with pc:=outputPC} := by
  exact ⟨⟨h.count,h.output_lower,h.fresh,h.root_words,h.stack,h.memory_prefix,h.index_frame,h.real_frame⟩,
    h.output_exact,h.frontier_exact,h.return_phase⟩

end NLARootStableResult
end
