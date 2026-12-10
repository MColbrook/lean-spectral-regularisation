module

public import SpectralRegularisation.Implementation.RootAssemblyQRComputedTriangularWork
public import SpectralRegularisation.Implementation.RootAssemblyQRPreviousGramWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix
theorem new_reconstruction_vector {n k:ℕ} (A:Matrix (Fin n) (Fin k) ℂ) (q:EuclideanSpace ℂ (Fin n))
    (R:Matrix (Fin k) (Fin k) ℂ) (a:EuclideanSpace ℂ (Fin k)) (d:ℝ):
    WithLp.toLp 2 (fun i=>(extendColumns A q*extendTriangular R a d) i (Fin.last k))=
      columnMap A a+(d:ℂ) • q:=by
  ext i
  change ((extendColumns A q*extendTriangular R a d):Matrix (Fin n) (Fin (k+1)) ℂ) i (Fin.last k)=
    (A *ᵥ WithLp.ofLp a) i+(d:ℂ)*q i
  exact new_reconstruction A q R a d i
end NLARootMixedQR
end
