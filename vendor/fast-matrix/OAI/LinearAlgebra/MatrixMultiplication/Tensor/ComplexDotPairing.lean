/- Local module-system compatibility port (AI-assisted,2026-11-30).
Added module/public-import/public-section visibility for Lean4.35.0.
Mathematical declarations and proof bodies are unchanged; see PORTING.md. -/
module

public import OAI.LinearAlgebra.MatrixMultiplication.Tensor.ComplexTensor
import all OAI.LinearAlgebra.MatrixMultiplication.Tensor.ComplexTensor

set_option backward.privateInPublic true

@[expose] public section

namespace OAI

/-! Finite coefficient tensors and their algebraic transformations. -/

open scoped BigOperators

namespace MatrixMultiplication.Foundation
namespace Tensor

section Pairing

variable {K U : Type*} [CommSemiring K] [DecidableEq U]

def dotPairing (U : Type*) [DecidableEq U] : Tensor K U U Unit :=
  fun i j _ => if i = j then 1 else 0

@[simp] theorem dotPairing_matching (i : U) :
    dotPairing (K := K) U i i () = 1 := by
  simp [dotPairing]

theorem contract_dotPairing [Fintype U] (a b : U → K) :
    contract (dotPairing (K := K) U) a b () = ∑ i, a i * b i := by
  classical
  simp [contract, dotPairing, ite_mul]

end Pairing

end Tensor
end MatrixMultiplication.Foundation

end OAI
