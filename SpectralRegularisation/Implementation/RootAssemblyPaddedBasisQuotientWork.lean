module


public import SpectralRegularisation.Implementation.RootAssemblyPaddedBasisAlgebraWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPaddedBasis
open Matrix

variable {m d : ℕ} {F : Type*} [Field F]

def crossQuotient (s : Fin m ⊕ Fin d → F) (N : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) F) :
    Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) F :=
  fun i j => match i,j with
  | .inl a,.inr b => N (.inl a) (.inr b) / (s (.inr b) - s (.inl a))
  | _,_ => 0

/-- Injectivity of the already assembled spectrum makes every division
in the rectangular upper-right block valid in a field-operation machine. -/
theorem denominators {s : Fin m ⊕ Fin d → F} (h : Function.Injective s) (a : Fin m) (b : Fin d) :
    s (.inr b) - s (.inl a) ≠ 0 := by
  intro zero
  exact Sum.inr_ne_inl (h (sub_eq_zero.mp zero))

theorem divided_coupling (W : Matrix (Fin m) (Fin m) F) (T : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) F)
    (U : Matrix (Fin d) (Fin d) F) (v : Fin m → F) (w : Fin d → F) :
    crossQuotient (Sum.elim v w) (retained W * T * exceptional U) =
      coupling (fun i j => (W*T.toBlocks₁₂*U) i j / (w j-v i)) := by
  rw [coupling_product]
  ext (i | i) (j | j) <;> rfl

/-- All four full square products, a rectangular entrywise division and
the two similarities give the parent eigenbasis and its dual-row inverse. -/
theorem products_for_bases (S J T : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) F)
    (X W : Matrix (Fin m) (Fin m) F) (U V : Matrix (Fin d) (Fin d) F) (v : Fin m → F) (w : Fin d → F) :
    let D : Matrix (Fin m) (Fin d) F := fun i j => (W*T.toBlocks₁₂*U) i j / (w j-v i)
    let H := crossQuotient (Sum.elim v w) (retained W*T*exceptional U)
    S*(retained X+exceptional U+retained X*H)=S*fromBlocks X (X*D) 0 U ∧
      (retained W+exceptional V-H*exceptional V)*J=fromBlocks W (-(D*V)) 0 V * J := by
  intro D H
  have eq : H=coupling D := divided_coupling W T U v w
  rw [eq,assembled_right,assembled_left]
  exact ⟨rfl,rfl⟩

end NLARootAssemblyPaddedBasis
end
