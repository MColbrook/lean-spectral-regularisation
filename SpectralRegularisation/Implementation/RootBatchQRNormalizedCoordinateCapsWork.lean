module

public import SpectralRegularisation.Implementation.RootBatchPhysicalSourceRowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace NLARootBatch.Packed
open Matrix
open scoped BigOperators

theorem qr_coordinates_of_normalized_expansion {N : ℕ} (x : Fin N→EuclideanSpace ℂ (Fin N)) (c : Fin N→ℂ)
    (w : Fin N→EuclideanSpace ℂ (Fin N) →L[ℂ] ℂ) (bits : Fin N→ℕ)
    (dual : ∀ i k,w i (x k)=if i=k then 1 else 0) (budget : ∀ i,‖w i‖≤groupScale (bits i))
    (normed : ‖∑ k,c k • x k‖≤2) : ∀ i,‖c i‖≤2*groupScale (bits i):=by
  intro i
  have eq : w i (∑ k,c k • x k)=c i:=by
    simp only [map_sum,map_smul,dual,smul_eq_mul]
    simp [mul_ite]
  rw [←eq]
  calc ‖w i _‖ ≤ ‖w i‖*‖∑ k,c k • x k‖:=(w i).le_opNorm _
       _ ≤ groupScale (bits i)*2:=mul_le_mul (budget i) normed (norm_nonneg _) (by unfold groupScale;positivity)
       _ = _:=mul_comm _ _

theorem PaperRow.bounds_of_duals {N : ℕ} (s : PaperRow N) (w : Fin N→EuclideanSpace ℂ (Fin N) →L[ℂ] ℂ)
    (dual : ∀ i k,w i (s.original k)=if i=k then 1 else 0) (budget : ∀ i,‖w i‖≤groupScale (s.precision i))
    (V P : ℝ) (scale : V/P≤2) (measured : ‖s.ideal‖=V/P) :
    (∀ i,‖s.coordinates i‖≤2*groupScale (s.precision i)) ∧ ‖s.ideal‖≤2:=by
  have en:=measured.trans_le scale
  exact ⟨qr_coordinates_of_normalized_expansion s.original s.coordinates w s.precision dual budget en,en⟩
end NLARootBatch.Packed
end
