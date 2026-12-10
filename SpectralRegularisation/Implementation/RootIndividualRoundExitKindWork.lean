module

public import SpectralRegularisation.Implementation.RootIndividualRoundAfterStretchWork
public import SpectralRegularisation.Implementation.RootIndividualRoundWeightsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualReferenceSelector
open scoped Matrix.Norms.L2Operator

def retainedAfterScan (r : MachineState) : List ℕ :=
  (List.range (r.indices 0)).filter (fun i=>decide (score r i≤r.registers 114001^2))

theorem cutoff_partition (r : MachineState) : (retainedAfterScan r).length+badCount r=r.indices 0 := by
  have split (xs : List ℕ) :
      (xs.filter (fun i=>decide (score r i≤r.registers 114001^2))).length+
      (xs.filter (fun i=>decide (r.registers 114001^2 < score r i))).length=xs.length := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      by_cases good : score r j≤r.registers 114001^2
      · simp [good,not_lt.mpr good]; omega
      · simp [good,lt_of_not_ge good]; omega
  simpa only [retainedAfterScan,badCount,List.length_range] using split (List.range (r.indices 0))

/-- The measured decision at the end of the individual loop distinguishes the
paper's retained-reference return from the low-weight batch entry. -/
theorem classified_individual_exit {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {b r f : MachineState}
    (h : RoundObservation p A base j b r f) (acc : accelerated p) (stop : f.indices 114016≠1) :
    (f.indices 114016=0 ∧ f.indices 114013≤paperM p.n p.depth ∧
      (retainedAfterScan r).Nodup ∧ p.n-paperM p.n p.depth≤(retainedAfterScan r).length ∧
      (∀ i : Fin p.n, i.val∈retainedAfterScan r →
        ‖basisProjector (physicalX p.n b) (physicalW p.n b) i‖≤Q p*NLASpectralBounds.nearestGap (physicalValues p.n b) i)) ∨
    (f.indices 114016=2 ∧ paperM p.n p.depth < f.indices 114013 ∧ totalWeight r < p.n) := by
  have gate : ¬p.n < 1048576:=not_lt.mpr acc.2
  have allow:=h.allowance
  have bound:=h.threshold
  rw [if_neg gate] at allow bound
  have dec:=h.result.decision
  have measured:=h.result.cache.stable.bad
  by_cases ret : badCount r≤r.indices 114004
  · rw [if_pos ret] at dec
    have little : f.indices 114013≤paperM p.n p.depth:=by rw [measured,←allow];exact ret
    have total:=cutoff_partition r
    rw [h.scan_dimension] at total
    refine Or.inl ⟨dec,little,List.Nodup.filter _ List.nodup_range,by omega,?_⟩
    intro i hi
    have ok : score r i.val≤r.registers 114001^2:=of_decide_eq_true (List.mem_filter.mp hi).2
    rw [h.scores i,bound] at ok
    have gap:=(NLASpectralBounds.nearestGap_positive_attained_minimum _ h.injective i
      (NLASpectralBounds.fin_has_other_index p.order i)).1
    have pos : 0≤Q p:=by dsimp only [Q,M];have := p.radius_positive;positivity
    exact (div_le_iff₀ gap).mp ((sq_le_sq₀ (div_nonneg (norm_nonneg _) gap.le) pos).mp ok)
  · rw [if_neg ret] at dec
    have low : ¬r.indices 0≤totalWeight r:=by
      intro heft
      exact stop (dec.trans (if_pos heft))
    refine Or.inr ⟨dec.trans (if_neg low),?_,?_⟩
    · rw [measured,←allow];omega
    · rw [←h.scan_dimension];omega

end NLARootIndividualReference
end
