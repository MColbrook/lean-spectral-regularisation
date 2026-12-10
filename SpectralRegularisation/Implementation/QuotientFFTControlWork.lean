module

public import SpectralRegularisation.Implementation.QuotientFFTInvariantWork
public import SpectralRegularisation.Implementation.QuotientFFTActualProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTControl
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAQuotientFFTProgram NLAQuotientFFTCalls NLAQuotientFFTCached
open NLAQuotientFFTInvariant NLAQuotientFFTGeometry

theorem cached_of_high (ell D step source arena L stage width groups current dest other : ℕ)
    (s u : MachineState) (h : Cached ell D step source arena L stage width groups current dest other s)
    (hi : ∀i,63000 ≤ i → u.indices i=s.indices i) :
    Cached ell D step source arena L stage width groups current dest other u := by
  apply cached_transfer ell D step source arena L stage width groups current dest other s u h
  intro i hi'
  apply hi
  simp [cacheKeys] at hi'
  omega

theorem prepared_invariant (half power : Program)
    (ell D step source arena stage current dest other b next : ℕ)
    (xs : List Assignment)
    (hx : xs=setupAssignments ∨ xs=allocationAssignments ∨ xs=halfAssignments ∨
      xs=stageAssignments ∨ xs=advanceAssignments ∨ xs=returnAssignments)
    (initial s : MachineState) (h : RunInvariant ell D step source arena initial stage current dest other s)
    (hc : Cached ell D step source arena (2^ell) stage (2^stage) (2^(ell-stage)) current dest other (run xs s)) :
    RunInvariant ell D step source arena initial stage current dest other (prepared half power b next xs s) := by
  apply invariant_transfer ell D step source arena stage current dest other initial s _ h
  · apply cached_transfer _ _ _ _ _ _ _ _ _ _ _ _ (run xs s) _ hc
    intro i hi
    exact congrFun (prepared_indices half power b next xs s) i
  · exact prepared_memory half power b next xs s
  · intro i hi
    rw [prepared_indices]
    exact assignments_high xs hx s i hi
  · intro i hi
    exact congrFun (prepared_reals half power b next xs s) i

theorem next_groups_double (ell stage : ℕ) (hs : stage < ell) :
    2^(ell-stage)=2*((2^(ell-stage))/2) := by
  rw [dyadic_half (ell-stage) (by omega)]
  conv_lhs => rw [show ell-stage=(ell-stage-1)+1 by omega,pow_succ]
  omega

theorem next_groups_positive (ell stage : ℕ) (hs : stage < ell) :
    0 < (2^(ell-stage))/2 := by
  rw [dyadic_half (ell-stage) (by omega)]
  positivity

theorem stage_clock_capacity (ell D stage : ℕ) (hD : 0 < D) (hs : stage < ell) :
    NLAQuotientFFTStageOuterLoop.stageClock D (2^stage) ((2^(ell-stage))/2) ≤ 100*((2^ell)*D) := by
  have hc:=NLAQuotientFFTStageOuterLoop.stageClock_le_volume D (2^stage) ((2^(ell-stage))/2)
    hD (by positivity) (next_groups_positive ell stage hs)
  have hv : ((2^(ell-stage))/2)*(2^stage) ≤ 2^ell := by
    rw [stage_groups ell stage hs]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact hc.trans (Nat.mul_le_mul_left 100 (Nat.mul_le_mul_right D hv))

theorem iteration_clock_bound (ell D stage ticks : ℕ) (hD : 0 < D) (hs : stage < ell)
    (ht : ticks ≤ 100*((2^ell)*D)) :
    2+(3*((2^(ell-stage))/2)+7)+8+(ticks+1)+7 ≤ 200*((2^ell)*D)+50 := by
  have hq : (2^(ell-stage))/2 ≤ 2^ell:=
    (Nat.div_le_self _ 2).trans (groups_le_length ell stage (by omega))
  have hL : 2^ell ≤ (2^ell)*D:=by simpa using Nat.mul_le_mul_left (2^ell) hD
  omega

end NLAQuotientFFTControl
