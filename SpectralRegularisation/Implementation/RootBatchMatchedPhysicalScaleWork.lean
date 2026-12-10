module

public import SpectralRegularisation.Implementation.RootBatchWorkingScaleSpanWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLAResolventVectorAccuracy NLAResolventTrueVectors NLAResolventVectorAlgebra
open scoped Matrix.Norms.L2Operator

theorem matched_physical_scale {n r s : ℕ} (D : SourceData n r s) (i : Fin n) (z : ℂ)
    (close : ‖z-D.μ i‖≤D.H⁻¹^(60*n)) (a b : Fin r) (c d : Fin s)
    (right : ∀ k l,‖(rightSmall D.eigenvals z D.Q D.F D.S).adjugate k l‖≤‖(rightSmall D.eigenvals z D.Q D.F D.S).adjugate a b‖)
    (left : ∀ k l,‖(leftSmall D.eigenvals z D.Q D.F D.S).adjugate k l‖≤‖(leftSmall D.eigenvals z D.Q D.F D.S).adjugate c d‖)
    (h : ℕ) (cap : D.H≤(2:ℝ)^h) (st : MachineState) (pc : st.pc=0) (exp : st.indices 140=h*(8*n)+2)
    (side : Bool) (N V : ℝ)
    (trueNorm : N=if side then ‖sourceLeft D (D.μ i) c‖ else ‖sourceRight D (D.μ i) b‖)
    (nodeNorm : V=if side then ‖sourceLeft D z c‖ else ‖sourceRight D z b‖)
    (estimate : 19*V^2/20≤st.memory (st.indices 132699) ∧ st.memory (st.indices 132699)≤21*V^2/20) :
    ∃ t f,execute selectedScaleCode t st=some f ∧ Halted selectedScaleCode f ∧
      t≤56*(Nat.clog 2 (h*(8*n)+2+6)+1)+38 ∧ N/2≤f.registers 132605 ∧ f.registers 132605≤2*N ∧
      (∀ x,x<st.indices 125 → f.memory x=st.memory x) := by
  have hp : 0<D.H:=by linarith only [D.H_large]
  have low:=selected_true_vector_norm_lower D i z close a b c d right left
  have upper:=source_disk_vector_caps D i (D.μ i) b c (by simp;positivity)
  have inc : D.H^(6*n)≤D.H^(8*n):=pow_le_pow_right₀ (by linarith only [D.H_large]) (by omega)
  have node:=source_resolvent_vector_accuracy D i z close a b c d right left
  have pos : 0<D.H⁻¹^(8*n):=by positivity
  cases side <;> simp only [Bool.false_eq_true,if_false,if_true] at trueNorm nodeNorm
  · subst N;subst V
    exact physical_scale_from_envelope st pc h _ exp D.H _ _ hp cap (pos.trans_le low.1) (norm_nonneg _) low.1
      (upper.1.trans inc) (computed_norm_window D.dimension (norm_nonneg _) node.2.2.1) estimate
  · subst N;subst V
    exact physical_scale_from_envelope st pc h _ exp D.H _ _ hp cap (pos.trans_le low.2) (norm_nonneg _) low.2
      (upper.2.1.trans inc) (computed_norm_window D.dimension (norm_nonneg _) node.2.2.2.1) estimate
end NLARootBatch.Packed
end
