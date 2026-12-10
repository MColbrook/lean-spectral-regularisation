module


public import SpectralRegularisation.Implementation.RootAssemblyBasisFileSpectrumWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisFileConstantsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLARootAssemblyBasisWrite NLAMatrixMemoryRefinement NLABalancedRecoveryStageSequence

def spectralInputs:=sequenceProgram spectralDiagonal (sequenceProgram (sequenceProgram unitScalar (repeatAt (key 17))) (identityAt (key 18)))
def withSpectrum {n:ℕ} (vals:Fin n→ℂ) (M:File n):File n:=
  Function.update (Function.update (Function.update M 16 (Matrix.diagonal vals)) 17 (fun _ _=>1)) 18 1
def spectralCost (n:ℕ):=1000*(n+1)^2+9+1+(6*(n*n)+11+1+(6*(n*n)+4*n+36))

/-- Initialize all three denominator operands by ordinary instructions
from the actual preceding spectrum and rational scalar literals. -/
theorem prepare_spectral {n base:ℕ} (s:MachineState) (layout:Layout n base s)
    (room:s.indices 150136≤base) (space:2*n≤s.indices 150136):
    let v:Fin n→ℂ:=fun i=>NLAPolynomialDegree.readComplex s.memory (s.indices 150136-2*n) i.val
    From n base spectralInputs (spectralCost n) s (withSpectrum v (contents n base s)):=by
  intro v
  apply then_from layout (stored_diagonal s layout room space)
  intro g setup first
  have done:=from_runs (compose (ones_runs n base) (eye_runs n base)) g setup
  rw [first] at done
  exact done

theorem with_spectrum_fields {n:ℕ} (vals:Fin n→ℂ) (M:File n):
    withSpectrum vals M 16=Matrix.diagonal vals ∧ withSpectrum vals M 17=(fun _ _=>1) ∧ withSpectrum vals M 18=1:=by
  constructor
  · first | rfl | (ext i j <;> norm_num [withSpectrum,Function.update_apply])
  constructor
  · first | rfl | (ext i j <;> norm_num [withSpectrum,Function.update_apply])
  · first | rfl | (ext i j <;> norm_num [withSpectrum,Function.update_apply])

end NLARootAssemblyBasisFile
end
