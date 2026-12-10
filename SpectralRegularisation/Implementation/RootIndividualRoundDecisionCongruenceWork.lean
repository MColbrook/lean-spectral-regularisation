module

public import SpectralRegularisation.Implementation.RootIndividualRoundObservationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLAIndividualReferenceSelector

/-- The selector's two counts depend only on the physical ratios and the three
parameter words. In particular the scratch addresses may change between scans. -/
theorem selector_count_congruence (s t : MachineState) (n : ℕ)
    (ds : s.indices 0=n) (dt : t.indices 0=n)
    (radius : s.registers 114000=t.registers 114000)
    (threshold : s.registers 114001=t.registers 114001)
    (scores : ∀ i : Fin n,score s i=score t i) :
    badCount s=badCount t ∧ totalWeight s=totalWeight t := by
  have weights (i : ℕ) (hi : i<n) : weight s i=weight t i := by
    have same := scores ⟨i,hi⟩
    change score s i=score t i at same
    simp only [weight,active,ratioSq,ds,dt,radius,same]
  constructor
  · unfold badCount
    rw [ds,dt]
    congr 1
    apply List.filter_congr
    intro i hi
    have same:=scores ⟨i,List.mem_range.mp hi⟩
    change score s i=score t i at same
    rw [threshold,same]
  · unfold totalWeight
    rw [ds,dt]
    congr 1
    apply List.map_congr_left
    intro i hi
    exact weights i (List.mem_range.mp hi)

theorem observed_decision_stable {p : Parameters} {A base : CMatrix p.n} {j : ℕ}
    {b r f b' r' f' : MachineState}
    (h : RoundObservation p A base j b r f) (h' : RoundObservation p A base j b' r' f')
    (X : physicalX p.n b=physicalX p.n b') (W : physicalW p.n b=physicalW p.n b')
    (V : physicalValues p.n b=physicalValues p.n b') :
    f.indices 114016=f'.indices 114016 ∧ badCount r=badCount r' := by
  obtain ⟨bad,weights⟩:=selector_count_congruence r r' p.n h.scan_dimension h'.scan_dimension
    (h.radius.trans h'.radius.symm) (h.threshold.trans h'.threshold.symm) (by
      intro i
      rw [h.scores i,h'.scores i,X,W,V])
  refine ⟨?_,bad⟩
  rw [h.result.decision,h'.result.decision,bad,weights,h.allowance,h'.allowance,h.scan_dimension,h'.scan_dimension]

end NLARootIndividualReference
end
