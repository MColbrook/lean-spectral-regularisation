module

public import SpectralRegularisation.Implementation.RootAssemblyMomentLowNumeratorTargetsWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCoefficientBoundWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate
  NLARootBatch.ReferenceTransport NLAFFTClientCauchyDenseCanonicalData
  NLALocalIterationLowNumeratorFactorization NLALocalIterationMixedMomentContraction
theorem stored_target_coefficient_energy {n r l d k:ℕ} {D:SourceData n r l} {levels:Fin n→ℕ}
    {side:Bool} {z:Fin n→ℂ} {pick:Selected D z} {f:MachineState}
    (data:LowFactorTargets D levels side d z pick k f) (j:Fin n):
    vectorSquare (fun i=>rawMatrix f.memory (f.indices 184205) k n i j)≤
    4*vectorSquare (matApply (lowNumerator D levels side d) (fun h=>originalCofactorMatrix side D z pick h j)):=by
  let U:=rawMatrix f.memory (f.indices 132854) (n-d) k
  let H:=rawMatrix f.memory (f.indices 132780) k (numeratorWidth side r l)
  obtain ⟨eq,gram,squares,_,hc⟩:=data.factors
  have orth(i h:Fin k)(ne:i≠h):columnPairing U i h=0:=by
    have e:=congrFun (congrFun gram i) h
    rw [Matrix.diagonal_apply_ne _ ne] at e
    exact e
  rw [hc]
  exact coefficient_square_bound _ U H eq orth (fun h=>(squares h).1) _
end NLARootBatch.MomentConstruction
end
