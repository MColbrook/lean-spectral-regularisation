module

public import SpectralRegularisation.Implementation.BatchedModularCoreWork
public import SpectralRegularisation.Implementation.FixedArityToomWork

@[expose] public section

/-! BJMS2017 Figure1 lower-term reshaping. The scalar U-row is split into short coefficient
chunks, and its contribution is exactly reconstructed from TWO polynomial-matrix products,
rather than separate scalar transforms. The proof uses `NLAFixedArityToom.join_chunks`.
Source: Bostan, Jeannerod, Mouilleron and Schost (2017), doi:10.1137/16M1062855. -/
set_option autoImplicit false
noncomputable section
namespace NLABatchedPolynomialReshape
open Polynomial Matrix
open scoped BigOperators Classical

variable {α β γ : ℕ}

def joinRows {ι : Type} (c : ℕ) (M : Matrix (Fin γ) ι ℂ[X]) : ι → ℂ[X] :=
  fun j => ∑ i, X^(c*i.val)*M i j

def chunkRows (c γ : ℕ) (U : Fin α → ℂ[X]) : Matrix (Fin γ) (Fin α) ℂ[X] :=
  fun i l => NLAFixedArityToom.chunk (U l) c i.val

theorem chunkRows_degree (c γ : ℕ) (U : Fin α → ℂ[X])
    (i : Fin γ) (l : Fin α) : (chunkRows c γ U i l).degree<c :=
  NLAFixedArityToom.chunk_degree_lt (U l) c i.val

theorem join_chunkRows (c γ : ℕ) (U : Fin α → ℂ[X])
    (hU : ∀ l,(U l).degree<γ*c) : joinRows c (chunkRows c γ U)=U := by
  funext l
  have h := NLAFixedArityToom.join_chunks (U l) γ c (hU l)
  rw [NLAFixedArityToom.joinOuter_ofFn] at h
  exact h

theorem joinRows_mul {ι κ : Type} [Fintype ι] (c : ℕ)
    (A : Matrix (Fin γ) ι ℂ[X]) (B : Matrix ι κ ℂ[X]) :
    joinRows c (A*B)=(fun j => ∑ k,joinRows c A k*B k j) := by
  funext j
  simp only [joinRows,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

/-- The Figure1 lower term is obtained by two genuine polynomial-matrix
products on the short U-chunks. Every dimension may be zero. -/
theorem lower_term_two_products {ι : Type} [Fintype ι] (c γ : ℕ)
    (U : Fin α → ℂ[X]) (V : Matrix (Fin α) ι ℂ[X])
    (W : Matrix (Fin β) ι ℂ[X]) (hU : ∀ l,(U l).degree<γ*c) :
    joinRows c ((chunkRows c γ U*V)*W.transpose)=
      NLABatchedModularCore.weighted U (V*W.transpose) := by
  rw [Matrix.mul_assoc,joinRows_mul,join_chunkRows c γ U hU]
  rfl

/-- Algebraic implementation of one lower contribution in the recursive
degree-halving core. The degree bound is required only for the U-row reshape;
low V/W degrees are derived by remainder, not supplied. -/
theorem core_lower_term_two_products {ι : Type} [Fintype ι] (h c γ : ℕ)
    (U : Fin α → ℂ[X]) (V : Matrix (Fin α) ι ℂ[X])
    (W : Matrix (Fin β) ι ℂ[X]) (hU : ∀ l,(U l).degree<γ*c) :
    NLABatchedModularCore.weighted U
        (NLABatchedModularCore.lowMatrix h V*(NLABatchedModularCore.lowMatrix h W).transpose)=
      joinRows c ((chunkRows c γ U*NLABatchedModularCore.lowMatrix h V)*
        (NLABatchedModularCore.lowMatrix h W).transpose) :=
  (lower_term_two_products c γ U _ _ hU).symm

end NLABatchedPolynomialReshape
