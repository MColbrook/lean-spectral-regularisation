module

public import SpectralRegularisation.Implementation.RootGeneralSourceCorrectionRateWork

@[expose] public section

/-! Any halted execution of the deterministic source correction inherits
the checked uniform adoption clock and the corrected diagonalization. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate
  NLARootGeneralGenerator NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientCauchyDenseTailData NLAFFTClientStoredCandidatePrefix
  NLAFFTClientResolventStoredSourceData
open scoped Matrix.Norms.L2Operator

theorem adopted_trace_guarantee {q R n r s lambda qp F S query X W B : ℕ}
    (sch : NLAFixedRankMatrix.Scheme q R) (C : ℝ) (fast : FastCorrectedAdoption sch C)
    (D : SourceData n r s) (a : MachineState) (pc : a.pc=0)
    (inputs : NLALocalIterationCandidateData.Inputs n r s lambda qp F S query X W B a)
    (stored : Stored D lambda qp F S X W a) (live : Live n r s lambda qp F S query X W B)
    (oldSimple : Function.Injective D.eigenvals) (η : ℝ) (hp : 0≤η) (ho : η≤1)
    (fine : ∀ i,‖vectorWords n a.memory query i-D.μ i‖≤η*D.H⁻¹^(100*n))
    {u : ℕ} {f : MachineState} (run : execute (sourceCorrectionProgram sch) u a=some f)
    (halt : Halted (sourceCorrectionProgram sch) f) :
    (u:ℝ)≤C*(adoptionEnvelope n (max r s)+cofactorWeight n (max r s)) ∧
    let x:=rawMatrix f.memory (f.indices 129011) n n
    let w:=rawMatrix f.memory (bank f 45) n n
    let add:=rawMatrix f.memory (bank f 53) n n
    let z:=vectorWords n a.memory query
    w*x=1 ∧ x*w=1 ∧ ‖w‖≤2*D.H^(32*n) ∧ add=(x*diagonal z-D.B*x)*w ∧
      Real.sqrt (frobeniusSquared add)≤η ∧ D.B+add=x*diagonal z*w ∧ (D.B+add)*x=x*diagonal z := by
  obtain ⟨t,g,ex,hg,clock,_,_,_,_,_,_,_,_,_,_,data⟩:=
    fast D a pc inputs stored live oldSimple η hp ho fine
  obtain ⟨eq,same⟩:=execute_halted_trace_unique _ _ _ _ _ _ ex run hg halt
  subst t
  subst g
  exact ⟨clock,data⟩

end NLARootBatch
end
