module


public import Mathlib.Data.Matrix.Block

@[expose] public section


noncomputable section
section
set_option autoImplicit false
namespace NLARootAssemblyPaddedBasis
open Matrix

variable {m d : ℕ} {R : Type*} [Ring R]

def retained (X : Matrix (Fin m) (Fin m) R) : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) R :=
  fromBlocks X 0 0 0

def exceptional (U : Matrix (Fin d) (Fin d) R) : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) R :=
  fromBlocks 0 0 0 U

def coupling (D : Matrix (Fin m) (Fin d) R) : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) R :=
  fromBlocks 0 D 0 0

/-- Two full matrix products form the numerator of the cross-block correction. -/
theorem coupling_product (W : Matrix (Fin m) (Fin m) R) (T : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) R)
    (U : Matrix (Fin d) (Fin d) R) :
    retained W * T * exceptional U = coupling (W * T.toBlocks₁₂ * U) := by
  calc
    _ = retained W * fromBlocks T.toBlocks₁₁ T.toBlocks₁₂ T.toBlocks₂₁ T.toBlocks₂₂ * exceptional U := by
      rw [fromBlocks_toBlocks]
    _ = _ := by simp [retained,exceptional,coupling,fromBlocks_multiply]

/-- Assemble the right eigenbasis before the parent similarity. -/
theorem assembled_right (X : Matrix (Fin m) (Fin m) R) (U : Matrix (Fin d) (Fin d) R) (D : Matrix (Fin m) (Fin d) R) :
    retained X + exceptional U + retained X * coupling D = fromBlocks X (X * D) 0 U := by
  simp [retained,exceptional,coupling,fromBlocks_multiply,fromBlocks_add]

/-- Assemble the dual rows before multiplying on the right by the inverse parent similarity. -/
theorem assembled_left (W : Matrix (Fin m) (Fin m) R) (V : Matrix (Fin d) (Fin d) R) (D : Matrix (Fin m) (Fin d) R) :
    retained W + exceptional V - coupling D * exceptional V = fromBlocks W (-(D * V)) 0 V := by
  simp [retained,exceptional,coupling,fromBlocks_multiply,fromBlocks_add,sub_eq_add_neg,fromBlocks_neg]

end NLARootAssemblyPaddedBasis
end

end
