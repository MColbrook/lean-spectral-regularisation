module

public import SpectralRegularisation.Implementation.RootSeedPrefixRootWork

@[expose] public section

/-! Original raw parameters and the physical next-stage interfaces of the
executed seed prefix. All references to the intermediate coefficient state
are eliminated from these natural/real register conclusions. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrefixProperties
open DeterministicSpectralRegularisation

theorem actual_parameters {q R : ℕ} {initial coefficient final : MachineState}
    (h : NLARootSeedPrefixJitter.Result q R initial coefficient final) :
    final.indices 0=initial.indices 0 ∧ final.indices 91000=initial.indices 0 ∧
      final.registers 90000=initial.registers 89 ∧
      final.indices 91010=NLARootSeedRealPrecisionExecution.countLevel initial ∧
      final.indices 4500=NLARootSeedRootJitterProgram.precisionBits initial := by
  have hCount := h.coefficient_output.count
  have hDelta := h.coefficient_output.reals 89 (by decide)
  have hLevel : NLARootSeedRealPrecisionExecution.countLevel coefficient=
      NLARootSeedRealPrecisionExecution.countLevel initial := by
    unfold NLARootSeedRealPrecisionExecution.countLevel NLARootSeedRealPrecisionExecution.countInput
    rw [hCount,hDelta]
  have hPrecision : NLARootSeedRootJitterProgram.precisionBits coefficient=
      NLARootSeedRootJitterProgram.precisionBits initial := by
    unfold NLARootSeedRootJitterProgram.precisionBits
    rw [hCount,hLevel]
  exact ⟨h.target.dimension.trans hCount,h.target.cachedDimension.trans hCount,
    h.target.savedDelta.trans hDelta,h.target.level.trans hLevel,h.target.precision.trans hPrecision⟩

theorem actual_divisors {q R : ℕ} {initial coefficient final : MachineState}
    (h : NLARootSeedPrefixJitter.Result q R initial coefficient final)
    (hd : 0 < initial.registers 89) (hn : 2 ≤ initial.indices 0)
    (i j : Fin (initial.indices 0)) (hne : i≠j) :
    NLARootSeedPrefixJitter.values (initial.indices 0) final j-
      NLARootSeedPrefixJitter.shifted (initial.indices 0) final i i≠0 := by
  rw [←h.values_diagonal i]
  intro hz
  have he : NLARootSeedPrefixJitter.values (initial.indices 0) final j=
      NLARootSeedPrefixJitter.values (initial.indices 0) final i := sub_eq_zero.mp hz
  exact hne (h.injective he).symm

end NLARootSeedPrefixProperties
end
