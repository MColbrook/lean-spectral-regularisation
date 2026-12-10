module

public import SpectralRegularisation.Implementation.RootIndividualRoundObservationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
open scoped Matrix.Norms.L2Operator BigOperators

/-- Sum per-update gains along consecutive states. -/
theorem sum_update_gains (value weight : ℕ → ℝ) (k : ℕ)
    (step : ∀ i<k, value i+weight i/100≤value (i+1)) :
    value 0+(∑ i ∈ Finset.range k, weight i)/100≤value k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have old:=ih (fun i hi=>step i (Nat.lt_succ_of_lt hi))
    have last:=step k (Nat.lt_succ_self k)
    rw [Finset.sum_range_succ]
    linarith only [old,last]

/-- The paper's potential bound limits both the sum of individual weights and
the number of individual updates. Other improving branches can be assigned zero
individual weight when using the first conclusion. -/
theorem individual_weight_budget {p : Parameters} {A base : CMatrix p.n}
    (seed : TerminalSeed p A base) (states : ℕ → Point p.n) (weight : ℕ → ℝ) (k : ℕ)
    (initial : Real.log ‖base.charpoly.discr‖≤potential p (states 0))
    (step : ∀ i<k,potential p (states i)+weight i/100≤potential p (states (i+1)))
    (simple : (states k).B.charpoly.Separable) (norm : ‖(states k).B‖≤2) :
    (∑ i ∈ Finset.range k, weight i)<200*(p.n:ℝ)^2*(p.L:ℝ) ∧
      ((∀ i<k,(p.n:ℝ)≤weight i) → (k:ℝ)<200*(p.n:ℝ)*(p.L:ℝ)) := by
  have total:=sum_update_gains (fun i=>potential p (states i)) weight k step
  have nz:=NLABrentKungPencilAlgebra.monic_separable_discr_ne_zero _ (states k).B.charpoly_monic simple
  have cap:=potential_upper p base (states k) seed.discriminant nz norm
  have budget : (∑ i ∈ Finset.range k,weight i)<200*(p.n:ℝ)^2*(p.L:ℝ) := by
    linarith only [initial,total,cap]
  refine ⟨budget,?_⟩
  intro hefty
  have lower := Finset.sum_le_sum (s:=Finset.range k)
    (fun i hi=>hefty i (Finset.mem_range.mp hi))
  have lo : (k:ℝ)*(p.n:ℝ)≤∑ i ∈ Finset.range k,weight i := by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using lower
  have pos : 0<(p.n:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<2) p.order)
  by_contra! large
  have compare:=mul_le_mul_of_nonneg_right large pos.le
  nlinarith only [compare,lo,budget]

end NLARootIndividualReference
end
