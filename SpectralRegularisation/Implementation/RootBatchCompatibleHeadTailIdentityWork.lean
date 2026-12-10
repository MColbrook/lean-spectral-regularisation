module

public import SpectralRegularisation.Implementation.RootBatchTargetMomentSourceWork

@[expose] public section
/- The two finite-sum identities and their proofs are adapted from the finite-sum proof in
RootBatchMomentHeadTailIdentityWork. This narrower import reuses the submission evaluator's
existing Ray environment. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentEmbed
open NLALocalIterationMixedMomentContraction
open scoped BigOperators

/-- A full-precision scalar head is a single exact constant feature.
It does not enlarge the mixed-moment evaluator by the head dimension. -/
theorem head_tail_quadratic {m : ℕ} (G : Fin (m+1)→Fin (m+1)→ℂ)
    (c : Fin (m+1)→ℂ) (one : c 0=1)
    (row : ∀ i : Fin m,G 0 i.succ=0) (column : ∀ i : Fin m,G i.succ 0=0) :
    quadraticForm G c = G 0 0 +
      quadraticForm (fun i j : Fin m=>G i.succ j.succ) (fun i : Fin m=>c i.succ) := by
  unfold quadraticForm
  rw [Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ,one,row,column]

theorem head_tail_real {m : ℕ} (G : Fin (m+1)→Fin (m+1)→ℂ)
    (c : Fin (m+1)→ℂ) (H : ℝ) (head : G 0 0=(H:ℂ))
    (one : c 0=1) (row : ∀ i : Fin m,G 0 i.succ=0) (column : ∀ i : Fin m,G i.succ 0=0) :
    (quadraticForm G c).re=H+
      (quadraticForm (fun i j : Fin m=>G i.succ j.succ) (fun i : Fin m=>c i.succ)).re := by
  rw [head_tail_quadratic G c one row column,head]
  rfl

end NLARootBatch.MomentEmbed
end
