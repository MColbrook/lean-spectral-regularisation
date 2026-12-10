module

public import SpectralRegularisation.Implementation.RootBatchActualCountSelectsCofactorSourcesWork
public import SpectralRegularisation.Implementation.LocalIterationCauchyMatrixExecutionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace NLARootBatch.Pairing
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLAResolventVectorAccuracy NLAResolventVectorAlgebra
  NLAResolventVectorDerivatives NLARootGeneralCandidate NLAFFTClientCauchyDenseCanonicalData NLARootBatch.Gather
def tripleTerm (mem:ℕ→ℝ) (right jet left n r s i α β:ℕ):ℂ:=
  NLAPolynomialDegree.readComplex mem left (i*s+α)*
  NLAPolynomialDegree.readComplex mem jet ((α*r+β)*n+i)*
  NLAPolynomialDegree.readComplex mem right (β*n+i)
def pairingSum (mem:ℕ→ℝ) (right jet left n r s i:ℕ):ℂ:=
  -∑ α∈Finset.range s,∑ β∈Finset.range r,tripleTerm mem right jet left n r s i α β
theorem sum_from_actual_derivative {n r s:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z}
    {a:MachineState} (data:AbsoluteAdjugateSources D z pick a) (jet:ℕ)
    (deriv:∀ (α:Fin s) (β:Fin r) (i:Fin n),NLAPolynomialDegree.readComplex a.memory jet ((α.val*r+β.val)*n+i.val)=
      interactionDerivative D.eigenvals (z i) D.Q D.S α β) (i:Fin n):
    pairingSum a.memory (a.indices 113711) jet (a.indices 113712) n r s i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i):=by
  rw [sourcePairing_eq_resolvent_formula];unfold pairingSum
  congr 1
  rw [←Fin.sum_univ_eq_sum_range]
  simp_rw [←Fin.sum_univ_eq_sum_range]
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro β hb
  apply Finset.sum_congr rfl
  intro α ha
  unfold tripleTerm
  have l:=data.L i α
  have r:=data.R β i
  change NLAPolynomialDegree.readComplex a.memory (a.indices 113712) (i.val*s+α.val)=_ at l
  change NLAPolynomialDegree.readComplex a.memory (a.indices 113711) (β.val*n+i.val)=_ at r
  rw [l,deriv,r]
  rfl
end NLARootBatch.Pairing
end
