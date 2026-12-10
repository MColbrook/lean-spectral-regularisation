module

public import SpectralRegularisation.Implementation.QuotientPolynomialFoldInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientPolynomialFoldSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAQuotientPolynomialFoldProgram NLAQuotientPolynomialFoldCalls
open NLAQuotientPolynomialFoldCached NLAQuotientPolynomialFoldInvariant

theorem setup_execution (L D source output : ℕ) (initial : MachineState)
    (hp : initial.pc=address 0) (hL : initial.indices 67000=L) (hD : initial.indices 67001=D)
    (hs : initial.indices 67002=source) (ho : initial.indices 67003=output) :
    ∃final,execute foldProgram 15 initial=some final ∧ final.pc=address 1 ∧
      RunInvariant L D source output initial 0 final := by
  let final:=prepared 0 1 setupAssignments initial
  have hc:=setup_cached L D source output {initial with pc:=0} hL hD hs ho
  refine ⟨final,NLAQuotientPolynomialFoldCalls.setup_execution 0 1 setupAssignments (by decide) rfl initial hp,
    rfl,?_,by omega,?_,?_,?_,?_⟩
  · exact cached_transfer _ _ _ _ _ _ _ hc (fun _ _=>rfl)
  · intro r hr
    omega
  · intro x _
    exact congrFun (prepared_memory 0 1 setupAssignments initial) x
  · intro i hi
    rw [show final.indices=(run setupAssignments initial).indices from prepared_indices 0 1 setupAssignments initial]
    exact assignments_high setupAssignments (Or.inl rfl) initial i hi
  · intro i _
    exact congrFun (prepared_reals 0 1 setupAssignments initial) i

end NLAQuotientPolynomialFoldSetup
