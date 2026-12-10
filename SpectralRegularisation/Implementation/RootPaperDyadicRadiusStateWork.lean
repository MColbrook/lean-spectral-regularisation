module

public import SpectralRegularisation.Implementation.RootPaperDyadicRadiusDataWork

@[expose] public section

/-! Frames and semantic loop invariants for actual radius states. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPaperDyadicRadius
open DeterministicSpectralRegularisation

theorem prepared_ready (initial : MachineState) : Ready initial 0 (prepared initial) := by
  refine {
    pc:=rfl
    memory:=rfl
    indices:=?_
    reals:=?_
    count:=by simp [prepared]
    one:=by simp [prepared]
    half:=by simp [prepared]
    threshold:=by simp [prepared]
    radius:=by simp [prepared]}
  · intro i h701 h702
    simp [prepared,Function.update_of_ne h701,Function.update_of_ne h702]
  · intro i hi
    simp only [prepared,Function.update_apply]
    split_ifs <;> (first | rfl | omega)

theorem Ready.next {initial state : MachineState} {k : ℕ} (h : Ready initial k state) :
    Ready initial (k+1) (loopNext state) := by
  refine {
    pc:=rfl
    memory:=h.memory
    indices:=?_
    reals:=?_
    count:=?_
    one:=?_
    half:=?_
    threshold:=?_
    radius:=?_}
  · intro i h701 h702
    simpa [loopNext,Function.update_of_ne h701] using h.indices i h701 h702
  · intro i hi
    have h180 : i≠106180 := by omega
    have h182 : i≠106182 := by omega
    simpa [loopNext,Function.update_of_ne h180,Function.update_of_ne h182] using h.reals i hi
  · simp [loopNext,h.count,h.one]
  · simpa [loopNext] using h.one
  · simpa [loopNext] using h.half
  · simpa [loopNext] using h.threshold
  · simp [loopNext,h.radius,h.half,pow_succ]

theorem stopped_radius (state : MachineState) : (stopped state).registers 106180=state.registers 106180 := by
  simp [stopped]

theorem stopped_count (state : MachineState) : (stopped state).indices 107701=state.indices 107701 := rfl

theorem stopped_Result {initial state : MachineState}
    (hx : 0 < threshold initial) (hu : threshold initial < 1)
    (h : Ready initial (halvingCount (threshold initial)) state) : Result initial (stopped state) := by
  have hRadius : (stopped state).registers 106180=(1/2:ℝ)^(halvingCount (threshold initial)) :=
    (stopped_radius state).trans h.radius
  have hCount : (stopped state).indices 107701=halvingCount (threshold initial) := h.count
  have hPositive:=halvingCount_positive (threshold initial) hx hu
  refine {
    memory:=h.memory
    indices:=h.indices
    reals:=?_
    threshold_value:=?_
    count_value:=hCount
    radius_value:=?_
    radius_zpow:=?_
    positive:=?_
    lt_one:=?_
    feasible:=?_
    next_failure:=?_
    minimal:=?_
    largest_dyadic:=?_}
  · intro i hi
    have h182 : i≠106182 := by omega
    simpa [stopped,Function.update_of_ne h182] using h.reals i hi
  · simpa [stopped] using h.threshold
  · rw [hCount];exact hRadius
  · rw [hRadius,hCount];exact radius_as_zpow _
  · rw [hRadius];exact pow_pos (by norm_num) _
  · rw [hRadius]
    have hp:=pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) hPositive
    have hp' : (1/2:ℝ)^(halvingCount (threshold initial)) ≤ 1/2 := by simpa using hp
    exact hp'.trans_lt (by norm_num)
  · rw [hRadius];exact halvingCount_spec (threshold initial) hx
  · rw [hRadius];exact halvingCount_next_failure (threshold initial) hx hu
  · intro k hk
    rw [hCount] at hk
    exact halvingCount_min (threshold initial) hx k hk
  · intro j hj
    rw [hRadius]
    exact halvingCount_largest_dyadic (threshold initial) hx hu j hj

end NLARootPaperDyadicRadius
end
