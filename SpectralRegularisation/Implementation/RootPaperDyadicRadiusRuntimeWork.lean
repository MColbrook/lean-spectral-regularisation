module

public import SpectralRegularisation.Implementation.RootPaperDyadicRadiusMathWork
public import SpectralRegularisation.Implementation.RootPaperDyadicRadiusProgramWork
public import SpectralRegularisation.Implementation.RootOldPoleRadiusDyadicWork

@[expose] public section

/-! The O(L) bound is conditional on the actual seed cover. Raw legal
input termination has no such premise. The exact paper radius lower
estimate is attributed reuse of the independently reviewed pure lemma. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPaperDyadicRadius
open DeterministicSpectralRegularisation

theorem radiusProgram_cover_clock (initial : MachineState)
    (hn : 2 ≤ initial.indices 0) (hL : 1 ≤ initial.indices 91010)
    (hm : 1 ≤ initial.indices 107700) (hmn : initial.indices 107700 ≤ initial.indices 0)
    (hd : 0 < initial.registers 90000) (hu : initial.registers 90000 < 1/2)
    (hCover : 64*(initial.indices 0:ℝ)/initial.registers 90000 ≤
      (2:ℝ)^(initial.indices 91010)) :
    halvingCount (threshold initial) ≤ 42+5*initial.indices 91010 ∧
      4*halvingCount (threshold initial)+16 ≤ 200*(initial.indices 91010+1) := by
  have hx:=threshold_positive initial (by omega) hL hm hd
  have hxOne:=threshold_lt_one initial hn hL hm hmn hd hu
  have hR:=NLARootOldPoleRadiusDyadic.radius_lower (initial.registers 90000)
    ((1/2:ℝ)^(halvingCount (threshold initial))) (by omega : 1 ≤ initial.indices 0) hL hm hd
    (by linarith only [hu]) hCover
    (pow_pos (by norm_num) _)
    (pow_le_one₀ (by norm_num) (by norm_num))
    (by simpa only [threshold] using halvingCount_next_failure (threshold initial) hx hxOne)
  have hLower : (1/2:ℝ)^(42+5*initial.indices 91010) ≤
      (1/2:ℝ)^(halvingCount (threshold initial)) := by
    simpa only [one_div,inv_pow] using hR
  have hCount:=count_le_of_radius_lower (threshold initial) (42+5*initial.indices 91010) hLower
  exact ⟨hCount,by omega⟩

end NLARootPaperDyadicRadius
end
