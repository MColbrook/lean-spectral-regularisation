module

public import SpectralRegularisation.Implementation.RootAssemblyActualTrialSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ActualTrial
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential NLAResolventTrueVectors
/-- The input matrix needed for addition is already present in the retained reference.
Transport only its original live words and its pointer into the current stage. -/
theorem retained_baseline {p:Parameters} {A seed:CMatrix p.n} {j r l:ℕ} {a ready sel f:MachineState}
    (obs:RoundObservation p A seed j a ready sel) (D:SourceData p.n r l)
    (x:D.X₀=physicalX p.n a) (w:D.W₀=physicalW p.n a) (nodes:D.eigenvals=physicalValues p.n a)
    (live:a.indices 120001+2*p.n*p.n≤a.indices 31) (ptr:f.indices 120001=a.indices 120001)
    (grow:a.indices 31≤f.indices 31) (mem:∀ z, z < a.indices 31 → f.memory z=a.memory z):
    StoredMatrix (D.X₀*diagonal D.eigenvals*D.W₀) 120001 f := by
  have old:StoredMatrix (D.X₀*diagonal D.eigenvals*D.W₀) 120001 a:=by
    refine ⟨live,?_⟩;rw [x,w,nodes];exact obs.diagonalization
  exact stored_matrix_transfer old ptr grow mem
end NLARootBatch.ActualTrial
end
