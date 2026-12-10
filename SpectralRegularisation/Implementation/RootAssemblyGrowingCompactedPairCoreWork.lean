module

public import SpectralRegularisation.Implementation.RootAssemblyGrowingCoordinatesCoreWork
public import SpectralRegularisation.Implementation.RootAssemblyGrowingThinFactorTransportWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLAFFTClientCauchyDenseCanonicalData NLALocalIterationLowNumeratorFactorization
open scoped Matrix.Norms.L2Operator

/-- Two computed thin factorizations, including a possible empty basis, give the
small core of the true perturbation and its uniform operator-norm estimate. -/
theorem compacted_pair_core {n k r l qr qc sr sc : ℕ} (s : MachineState)
    (U V : Matrix (Fin n) (Fin k) ℂ) (K : Matrix (Fin k) (Fin k) ℂ)
    (right : ThinFactor U r qr qc s) (left : ThinFactor V l sr sc s) :
    let Q:=rawMatrix s.memory qr n r
    let S:=rawMatrix s.memory sr n l
    let C:=rawMatrix s.memory qc r k
    let D:=rawMatrix s.memory sc l k
    let M:=U*K*Vᴴ
    let F:=C*K*Dᴴ
    M=Q*F*Sᴴ ∧ ‖F‖≤4*‖M‖ := by
  intro Q S C D M F
  obtain ⟨_,_,_,ueq,qGram,qBounds,_⟩:=right
  obtain ⟨_,_,_,veq,sGram,sBounds,_⟩:=left
  have eq:M=Q*F*Sᴴ:=by
    change U*K*Vᴴ=Q*(C*K*Dᴴ)*Sᴴ
    rw [ueq,veq,Matrix.conjTranspose_mul]
    simp only [Q,S,C,D,Matrix.mul_assoc]
  exact ⟨eq,(recovered_core Q S _ _ M F qGram sGram (fun i=>(qBounds i).1) (fun i=>(sBounds i).1) eq).2⟩
end NLARootBatch.FactoredPerturbation
end
