module

public import SpectralRegularisation.Implementation.RootBatchReferenceLowTargetsArenaWork

@[expose] public section
noncomputable section
namespace NLARootBatch.MomentConstruction

theorem low_targets_added_bound (n d w : ℕ) (hw : w ≤ n) :
    lowTargetsAdded n d w ≤ 200 * (n + 1)^2 := by
  have hk : n - d ≤ n := Nat.sub_le _ _
  have lhs := Nat.mul_le_mul hk hw
  have rhs := Nat.mul_le_mul hw hw
  have wn := Nat.mul_le_mul_right n hw
  have nw := Nat.mul_le_mul_left n hw
  unfold lowTargetsAdded NLALocalIterationLowNumeratorInitializationProgram.arenaWords
  nlinarith only [hk, hw, lhs, rhs, wn, nw, Nat.zero_le n]

end NLARootBatch.MomentConstruction
end
