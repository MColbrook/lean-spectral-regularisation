module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdContinuingNodeRunWork

@[expose] public section

/-! Whole semantic execution of the one fixed HGCD controller, by strong
induction on actual degree. No recursive execution premise remains in the
public endpoint. Charged total-time estimation remains a separate obligation. -/

noncomputable section
namespace NLAPolynomialHalfGcdWholeNodeRun
open DeterministicSpectralRegularisation Polynomial
open NLAPolynomialHalfGcdRunSpec NLAPolynomialHalfGcdContinuingState
open NLAPolynomialHalfGcdAlgebra

theorem node_run (radix B : ℕ) (hk : 2 ≤ radix) (f g : Polynomial ℂ) (initial : MachineState)
    (input : NodeInputs radix B f g initial) :
    ∃ ticks final,NodeRun radix B f g initial ticks final := by
  classical
  have whole : ∀ n : ℕ,∀ f g : Polynomial ℂ,f.natDegree = n → ∀ initial : MachineState,
      NodeInputs radix B f g initial → ∃ ticks final,NodeRun radix B f g initial ticks final := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n smaller =>
      intro f g degree initial input
      by_cases hBase : g = 0 ∨ f.natDegree = 0
      · obtain ⟨ticks,final,run,cost⟩ := base_node_run radix B f g initial input hBase
        exact ⟨ticks,final,run⟩
      have hg : g ≠ 0 := by intro h;exact hBase (Or.inl h)
      have hn : 0 < f.natDegree := by by_contra h;exact hBase (Or.inr (by omega))
      have induction : ∀ u v start,u.natDegree < f.natDegree → NodeInputs radix B u v start →
          ∃ ticks final,NodeRun radix B u v start ticks final := by
        intro u v start rank childInput
        exact smaller u.natDegree (by rw [←degree];exact rank) u v rfl start childInput
      by_cases hStop : (act (firstPrefix f g) f g).2 = 0 ∨
          (act (firstPrefix f g) f g).2.natDegree < (f.natDegree+1)/2
      · exact NLAPolynomialHalfGcdStoppedNodeRun.stopped_node_run radix B hk f g initial input hg hn induction hStop
      · exact NLAPolynomialHalfGcdContinuingNodeRun.continuing_node_run radix B hk f g initial input hg hn induction hStop
  exact whole f.natDegree f g rfl initial input

end NLAPolynomialHalfGcdWholeNodeRun
end
