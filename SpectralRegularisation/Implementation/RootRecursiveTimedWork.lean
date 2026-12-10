module

public import SpectralRegularisation.Implementation.RootRecursiveTimedCompositionWork
public import SpectralRegularisation.Implementation.RootRecursionLogBudgetWork
public import SpectralRegularisation.Implementation.RootRecursiveInitializedTopWork

@[expose] public section

/-! Full charged runtime of one fixed ordinary root solver. All finite local
cost obligations and smaller-degree hypotheses are discharged here. Neither
the global envelope, its constants, the input-size logarithm nor a recursion
tree is an input to the program. This is a polynomial root component, not
the manuscript matrix perturbation, diagonalization and complexity theorem.
The two-instruction wrapper initializes its stack and phase and is charged.
The source polynomial words and the genuine high memory/register frames
are retained through RootPost; its stack reference is explicitly cleared.
-/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveTimed
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootRecursiveCertifiedContract NLARootRecursionGlobalProfile
  NLARootRecursionConcreteAllocation NLARootRecursionLocalBudget
  NLARootRecursionLogBudget NLARootRecursionLogSize NLARootRecursionPositiveMass
  NLARootStableResult NLARootRecursiveOutput

theorem certified_solves_degree (n rootBits initialArena m : ℕ) :
    CertifiedSolvesDegree (profile n rootBits initialArena (growth n rootBits))
      (budget n rootBits initialArena) m := by
  apply NLARootRecursiveTimedComposition.solves_degree n rootBits initialArena
    (budget n rootBits initialArena) (base_bound n rootBits initialArena)
  · intro m bits source arena top phase k tag Fo Go frame hm hSmall hProfile hSource hkpos hk hTag hFo hGo hWork hFrame
    exact small_parent_bound n rootBits initialArena m bits source arena top phase k frame Fo Go tag
      hProfile hm hSmall hk hSource hWork hFo hGo (by rcases hTag with rfl|rfl <;> decide) hFrame
  · intro m bits source arena top phase k tag Fo Go frame queryArena hm hProfile hSource hkpos hk hTag hFo hGo hWork hQuery hFrame
    exact large_parent_bound n rootBits initialArena m bits source arena top phase k frame Fo Go tag queryArena
      hProfile hm hk hSource hWork hFo hGo (by rcases hTag with rfl|rfl <;> decide) hQuery hFrame

theorem rootProgram_correct (m bits source arena : ℕ)
    (p : ℂ[X]) (hp : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z,p.IsRoot z → ‖z‖≤1) (hSeparate : source+2*(m+1)≤arena)
    (initial : MachineState) (hpc : initial.pc=0)
    (hM : initial.indices 0=m) (hBits : initial.indices 4500=bits)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hWords : ∀ j<m+1,readComplex initial.memory source j=p.coeff j) :
    ∃ ticks final,execute NLARootRecursiveInitializedTop.rootProgram ticks initial=some final ∧
      Halted NLARootRecursiveInitializedTop.rootProgram final ∧
      RootPost m bits arena p (NLARootRecursiveInitializedTop.cleared initial) final ∧
      final.indices 19=arena ∧ final.indices 20=arena+2*m ∧
      final.indices 5=0 ∧ final.indices 33000=0 ∧
      (ticks:ℝ)≤rootCoefficient*weight m*(inputLog m bits arena:ℝ)^12 := by
  obtain ⟨ticks,final,hRun,hHalt,post,hOutput,hFront,hStack,hPhase,hClock⟩:=
    NLARootRecursiveInitializedTop.execute_of_global_solver (budget m bits arena)
      (budget_positive m bits arena).le m bits source arena (growth m bits)
      (certified_solves_degree m bits arena m) p hp hDegree hUnit hSeparate
      initial hpc hM hBits hSource hArena hWords
  exact ⟨ticks,final,hRun,hHalt,post,hOutput,hFront,hStack,hPhase,
    time_bound_from_budget m bits arena ticks hClock⟩

theorem exists_uniform_root_program : ∃ program : Program,∃ C : ℝ,0<C ∧
    ∀ (m bits source arena : ℕ) (p : ℂ[X]),p.Monic → p.natDegree=m →
      (∀ z,p.IsRoot z → ‖z‖≤1) → source+2*(m+1)≤arena →
      ∀ initial : MachineState,initial.pc=0 → initial.indices 0=m → initial.indices 4500=bits →
        initial.indices 15=source → initial.indices 17=arena →
        (∀ j<m+1,readComplex initial.memory source j=p.coeff j) →
        ∃ ticks final,execute program ticks initial=some final ∧ Halted program final ∧
          RootPost m bits arena p (NLARootRecursiveInitializedTop.cleared initial) final ∧
          final.indices 19=arena ∧ final.indices 20=arena+2*m ∧
          final.indices 5=0 ∧ final.indices 33000=0 ∧
          (ticks:ℝ)≤C*weight m*(inputLog m bits arena:ℝ)^12 := by
  exact ⟨NLARootRecursiveInitializedTop.rootProgram,rootCoefficient,root_coefficient_positive,
    rootProgram_correct⟩

end NLARootRecursiveTimed
end
