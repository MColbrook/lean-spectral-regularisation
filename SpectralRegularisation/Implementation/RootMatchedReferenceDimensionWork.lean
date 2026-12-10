module

public import SpectralRegularisation.Implementation.RootMatchedRepresentedReferenceWork

@[expose] public section

/-! State the matched-root call at the input dimension, retaining the
source factors without a change of index type in the client. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix Polynomial DeterministicSpectralRegularisation NLAResolventTrueVectors
  NLARootLocalStagePotential NLALocalIterationImplicitReference
open scoped BigOperators Matrix.Norms.L2Operator

theorem matched_source_at_dimension {n r s : ℕ} (a : MachineState) (p : Parameters) (D : SourceData n r s)
    (geo : Geometry a) (hn : order a=n) (hp : p.n=n)
    (hL : a.indices 91010=p.L) (oh : D.H=H p) (mat : HEq (currentMatrix a) D.B) :
    ∃ (t : ℕ) (f : MachineState) (D' : SourceData n r s),
      execute NLARootAdoptionRoot.rootProgram t {a with pc:=0}=some f ∧ Halted NLARootAdoptionRoot.rootProgram f ∧
      (t:ℝ)≤NLARootAdoptionRoot.timeBudget {a with pc:=0} ∧
      Result (NLARootAdoptionPrecisionProgram.prepared {a with pc:=0}) f ∧
      f.indices 4500=2*NLALocalIterationRootPrecisionProgram.requestedBits p.n p.L ∧
      D'.B=D.B ∧ D'.X₀=D.X₀ ∧ D'.W₀=D.W₀ ∧ D'.eigenvals=D.eigenvals ∧ D'.Q=D.Q ∧ D'.F=D.F ∧ D'.S=D.S ∧
      D'.H=D.H ∧ D'.γR=D.γR ∧ D'.γL=D.γL ∧
      ∀ i,‖NLAPolynomialDegree.readComplex f.memory (f.indices 96081) i.val-D'.μ i‖≤eta p*(D'.H⁻¹)^(100*n) := by
  subst n
  exact matched_for_represented a p D geo hp.symm hL oh (eq_of_heq mat).symm

end NLARootIndividualReference
end
