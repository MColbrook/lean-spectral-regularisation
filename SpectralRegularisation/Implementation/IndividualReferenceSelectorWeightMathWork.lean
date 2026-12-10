module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorDefinitionsWork
public import SpectralRegularisation.Implementation.NaturalCeilLogWork

@[expose] public section

/-! Integer weights are specified by exact power comparisons. No logarithm is
executed; the physical producer constructs and descends a squaring table. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorWeightMath
open DeterministicSpectralRegularisation NLAIndividualReferenceSelector
open scoped Classical

theorem upperExponent_exists (a : ℝ) : ∃ k : ℕ, a < (4 : ℝ)^k :=
  pow_unbounded_of_one_lt a (by norm_num)

theorem upperExponent_spec (a : ℝ) : a < (4 : ℝ)^upperExponent a := by
  have h := upperExponent_exists a
  simp only [upperExponent,dif_pos h]
  exact Nat.find_spec h

theorem upperExponent_before (a : ℝ) (k : ℕ) (hk : k < upperExponent a) :
    (4 : ℝ)^k ≤ a := by
  have h := upperExponent_exists a
  have hk' : k < Nat.find h := by simpa only [upperExponent,dif_pos h] using hk
  exact le_of_not_gt (Nat.find_min h hk')

theorem upperExponent_positive (a : ℝ) (ha : 1 ≤ a) : 0 < upperExponent a := by
  have h := upperExponent_spec a
  by_contra hz
  have he : upperExponent a = 0 := by omega
  rw [he,pow_zero] at h
  linarith

theorem active_ratio (initial : MachineState) (hn : 2 ≤ initial.indices 0)
    (i : ℕ) (ha : active initial i) : 256 < ratioSq initial i := by
  have hnR : (0 : ℝ) < (initial.indices 0 : ℝ) := by exact_mod_cast (by omega : 0 < initial.indices 0)
  have hd : 0 < (2 : ℝ)^32 * (initial.indices 0 : ℝ)^2 := by positivity
  apply (lt_div_iff₀ hd).2
  have h := ha
  dsimp [active] at h
  norm_num at h ⊢
  nlinarith

theorem active_upperExponent (initial : MachineState) (hn : 2 ≤ initial.indices 0)
    (i : ℕ) (ha : active initial i) : 5 ≤ upperExponent (ratioSq initial i) := by
  have hRatio := active_ratio initial hn i ha
  have hUpper := upperExponent_spec (ratioSq initial i)
  by_contra h
  have hp : (4 : ℝ)^upperExponent (ratioSq initial i) ≤ (4 : ℝ)^4 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at hp
  linarith

theorem inactive_weight (initial : MachineState) (i : ℕ) (ha : ¬ active initial i) :
    weight initial i = 0 := by simp only [weight,if_neg ha]

theorem active_weight_spec (initial : MachineState) (hn : 2 ≤ initial.indices 0)
    (i : ℕ) (_hi : i < initial.indices 0) (ha : active initial i) :
    4 ≤ weight initial i ∧
    (4 : ℝ) ^ weight initial i ≤ ratioSq initial i ∧
    ratioSq initial i < (4 : ℝ) ^ (weight initial i+1) := by
  have he := active_upperExponent initial hn i ha
  have hw : weight initial i = upperExponent (ratioSq initial i)-1 := by
    simp only [weight,if_pos ha]
  rw [hw]
  refine ⟨by omega,upperExponent_before _ _ (by omega),?_⟩
  have hsucc : upperExponent (ratioSq initial i)-1+1 = upperExponent (ratioSq initial i) := by omega
  rw [hsucc]
  exact upperExponent_spec _

theorem weight_unique (initial : MachineState) (hn : 2 ≤ initial.indices 0)
    (i k : ℕ) (hi : i < initial.indices 0) (ha : active initial i)
    (hk0 : (4 : ℝ)^k ≤ ratioSq initial i)
    (hk1 : ratioSq initial i < (4 : ℝ)^(k+1)) :
    weight initial i = k := by
  have hw := active_weight_spec initial hn i hi ha
  apply le_antisymm
  · by_contra h
    have hkn : k+1 ≤ weight initial i := by omega
    have hp : (4 : ℝ)^(k+1) ≤ (4 : ℝ)^weight initial i :=
      pow_le_pow_right₀ (by norm_num) hkn
    linarith
  · by_contra h
    have hwn : weight initial i+1 ≤ k := by omega
    have hp : (4 : ℝ)^(weight initial i+1) ≤ (4 : ℝ)^k :=
      pow_le_pow_right₀ (by norm_num) hwn
    linarith

theorem foldMax_lower (f : ℕ → ℝ) (l : List ℕ) (a : ℝ) :
    a ≤ l.foldl (fun best i => max best (f i)) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons i l ih =>
    exact (le_max_left _ _).trans (ih _)

theorem foldMax_member (f : ℕ → ℝ) (l : List ℕ) (a : ℝ) (i : ℕ) (hi : i ∈ l) :
    f i ≤ l.foldl (fun best j => max best (f j)) a := by
  induction l generalizing a with
  | nil => simp only [List.not_mem_nil] at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with h | h
    · subst i
      exact (le_max_right _ _).trans (foldMax_lower f l _)
    · exact ih _ h

theorem maxRatio_one_le (initial : MachineState) : 1 ≤ maxRatio initial :=
  foldMax_lower _ _ _

theorem ratio_le_maxRatio (initial : MachineState) (i : ℕ) (hi : i < initial.indices 0) :
    ratioSq initial i ≤ maxRatio initial :=
  foldMax_member _ _ _ _ (List.mem_range.mpr hi)

theorem depth_upper (initial : MachineState) :
    maxRatio initial < (4 : ℝ)^(2^depth initial) := by
  have hu := upperExponent_spec (maxRatio initial)
  have hp : upperExponent (maxRatio initial) ≤ 2^depth initial :=
    Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) _
  exact hu.trans_le (pow_le_pow_right₀ (by norm_num) hp)

theorem depth_before (initial : MachineState) (j : ℕ) (hj : j < depth initial) :
    (4 : ℝ)^(2^j) ≤ maxRatio initial := by
  exact upperExponent_before _ _ (NLANaturalCeilLog.power_lt_before_clog _ _ hj)

end NLAIndividualReferenceSelectorWeightMath
end
