module

public import SpectralRegularisation.Implementation.RootRecursiveContractWork
public import SpectralRegularisation.Implementation.RootRecursionTreeBoundWork

@[expose] public section

/-! Proof-only timed-call contract. Profile m bits source arena top phase
describes a call within ONE root invocation's global precision/address cap.
Neither Profile, D nor TraceTree is a machine input or new opcode. The final
time theorem must derive the profile, its child closure and every local
overhead inequality; this definition supplies none of those obligations.
The qualitative fixed-program solver has already been checked separately. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveCertifiedContract
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootRecursiveCoreProgram NLARootStableResult

abbrev CallProfile := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop

def CertifiedSolvesDegree (Profile : CallProfile) (D : ℝ) (m : ℕ) : Prop :=
  ∀ (bits source arena : ℕ) (p : ℂ[X]),p.Monic → p.natDegree=m →
    (∀ z,p.IsRoot z → ‖z‖≤1) → source+2*(m+1)≤arena →
    ∀ initial : MachineState,initial.pc=label 4 2 0 → initial.indices 0=m →
      initial.indices 4500=bits → initial.indices 15=source → initial.indices 17=arena →
      (∀ j<m+1,readComplex initial.memory source j=p.coeff j) →
      Profile m bits source arena (initial.indices 5) (initial.indices 33000) →
      ∃ ticks final,execute fixedProgram ticks initial=some final ∧
        final.pc=label 4 2 20 ∧ RootCallPost m bits arena p initial final ∧
        NLARootRecursionTreeBound.TraceTree D m ticks

end NLARootRecursiveCertifiedContract
end
