module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdTimedStoppedWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdTimedContinuingWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdClockTreeWork

@[expose] public section

/-! Actual whole-controller timing with a closed natural recurrence envelope.
No recursive run, local clock certificate or budget function is an input.
The fast asymptotic estimate of this envelope remains separate. -/

noncomputable section
namespace NLAPolynomialHalfGcdTimedWhole
open DeterministicSpectralRegularisation Polynomial
open NLAPolynomialHalfGcdRunSpec NLAPolynomialHalfGcdContinuingState
open NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdBounds NLAPolynomialHalfGcdLift
open NLAPolynomialHalfGcdClockBounds NLAPolynomialHalfGcdClockTree

theorem timed_node_run (radix B : ℕ) (hk : 2 ≤ radix) (f g : Polynomial ℂ) (initial : MachineState)
    (input : NodeInputs radix B f g initial) :
    ∃ ticks final,NodeRun radix B f g initial ticks final ∧ ticks ≤ clockTree radix B (f.natDegree+1) := by
  classical
  have whole : ∀ n : ℕ,∀ f g : Polynomial ℂ,f.natDegree = n → ∀ initial : MachineState,
      NodeInputs radix B f g initial → ∃ ticks final,NodeRun radix B f g initial ticks final ∧
        ticks ≤ clockTree radix B (f.natDegree+1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n smaller =>
      intro f g degree initial input
      let P := f.natDegree+1
      let a := firstRank f
      by_cases hBase : g = 0 ∨ f.natDegree = 0
      · obtain ⟨ticks,final,run,cost⟩ := base_node_run radix B f g initial input hBase
        refine ⟨ticks,final,run,?_⟩
        have second := input.second_count
        have base := base_le radix B P (by dsimp [P];omega)
        change initial.indices 1501 ≤ P at second
        change ticks ≤ clockTree radix B P
        have baseBound : ticks ≤ 24*P+280 := by change ticks ≤ 12*(P+initial.indices 1501)+280 at cost;omega
        exact baseBound.trans base
      have hg : g ≠ 0 := by intro h;exact hBase (Or.inl h)
      have hn : 0 < f.natDegree := by by_contra h;exact hBase (Or.inr (by omega))
      have pTwo : 2 ≤ P := by dsimp [P];omega
      have aEq : a = P-P/2 := rfl
      have aLt : a < P := by rw [aEq];omega
      have induction : ∀ u v start,u.natDegree < f.natDegree → NodeInputs radix B u v start →
          ∃ ticks final,NodeRun radix B u v start ticks final ∧ ticks ≤ clockTree radix B (u.natDegree+1) := by
        intro u v start rank childInput
        exact smaller u.natDegree (by rw [←degree];exact rank) u v rfl start childInput
      by_cases hStop : (act (firstPrefix f g) f g).2 = 0 ∨
          (act (firstPrefix f g) f g).2.natDegree < (f.natDegree+1)/2
      · obtain ⟨ticks,final,run,cost⟩ := NLAPolynomialHalfGcdTimedStopped.stopped_node_timed radix B
          (clockTree radix B) hk f g initial input hg hn induction hStop
        refine ⟨ticks,final,run,?_⟩
        have tree := children_le radix B P a 0 pTwo aLt (by omega) (by rw [aEq]) (by omega) (by rw [aEq];omega)
        rw [clockTree_zero,Nat.add_zero] at tree
        have first : firstLocal radix B P ≤ nodeLocal radix B P := by unfold nodeLocal;omega
        change ticks ≤ clockTree radix B a+firstLocal radix B P at cost
        exact (cost.trans (Nat.add_le_add_left first _)).trans tree
      · obtain ⟨ticks,final,run,cost⟩ := NLAPolynomialHalfGcdTimedContinuing.continuing_node_timed radix B
          (clockTree radix B) hk f g initial input hg hn induction hStop
        refine ⟨ticks,final,run,?_⟩
        let D := (act (firstPrefix f g) f g).2
        let shift := 2*(P/2)-D.natDegree
        let b := (highPart shift D).natDegree+1
        have degrees := NLAPolynomialHalfGcdSourceParameters.continuing_degrees f g input.first_nonzero input.degree_order hn hStop
        have sizes := NLAPolynomialHalfGcdSourceParameters.continuing_child_sizes f.natDegree D.natDegree hn
          degrees.2.2.1 degrees.2.2.2.1
        change 0 < a ∧ a < P ∧ 0 < D.natDegree+1-shift ∧ D.natDegree+1-shift < a ∧
          a+(D.natDegree+1-shift) ≤ P ∧ shift ≤ D.natDegree ∧ D.natDegree+1-shift ≤ P at sizes
        have bEq : b = D.natDegree+1-shift := by dsimp [b];rw [highPart_natDegree];omega
        have bLt : b < P := by rw [bEq];omega
        have bHalf : b ≤ P-P/2 := by rw [bEq,←aEq];omega
        have sum : a+b ≤ P := by rw [bEq];omega
        have tree := children_le radix B P a b pTwo aLt bLt (by rw [aEq]) bHalf sum
        change ticks ≤ clockTree radix B a+clockTree radix B b+nodeLocal radix B P at cost
        exact cost.trans tree
  exact whole f.natDegree f g rfl initial input

end NLAPolynomialHalfGcdTimedWhole
end
