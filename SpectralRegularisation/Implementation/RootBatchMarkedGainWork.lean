module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialBatchTerminalGainWork

@[expose] public section

/-! In the batch selector, the score is only a factor-four estimate of
the true projector/gap ratio. The literal strict flag threshold and the
sign overlap are enough for the strict marking bound in batch_gain. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLADegreeOneStationaryCount
open scoped Matrix.Norms.L2Operator

theorem flag_implies_marked (p : Parameters) {gap projector estimate overlap : ℝ}
    (g : 0<gap) (bound : estimate≤4*(projector/gap)) (flag : 4*M p<estimate)
    (sign : projector/((2:ℝ)^13*(p.n:ℝ))≤overlap) : 4*gap<(p.radius/16)*overlap := by
  have hn : (0:ℝ)<p.n:=by exact_mod_cast (show 0<p.n by have:=p.order;omega)
  have hr:=p.radius_positive
  have trueRatio : M p<projector/gap := by linarith
  have large:=(lt_div_iff₀ g).mp trueRatio
  unfold M at large
  have divEq : (2:ℝ)^20*(p.n:ℝ)/p.radius*gap=((2:ℝ)^20*(p.n:ℝ)*gap)/p.radius:=by ring
  rw [divEq] at large
  have weighted:=(div_lt_iff₀ hr).mp large
  have t:=(div_le_iff₀ (by positivity : 0 < (2:ℝ)^13*(p.n:ℝ))).mp sign
  have t':=mul_le_mul_of_nonneg_right t hr.le
  have cancel : (p.n:ℝ)*(4*gap)<(p.n:ℝ)*((p.radius/16)*overlap) := by
    nlinarith only [weighted,t',mul_pos hn g]
  exact (mul_lt_mul_iff_right₀ hn).mp cancel

theorem gain_from_computed_flags (p : Parameters) (ha : accelerated p)
    (D : SimpleMatrixPencil p.n) (E F0 : CMatrix p.n) (S : Finset (Fin p.n))
    (est : Fin p.n→ℝ) (A : ℕ) (c0 z : ℂ)
    (left : ‖(WithLp.toLp 2 D.u : EuclideanSpace ℂ (Fin p.n))‖≤1)
    (right : ‖(WithLp.toLp 2 D.v : EuclideanSpace ℂ (Fin p.n))‖≤1)
    (nom : frobeniusSquared F0≤1) (mass : (paperM p.n p.depth:ℝ)/25≤(S.card:ℝ))
    (upper : ∀ i∈S,est i≤4*(‖basisProjector D.X D.W i‖/NLASpectralBounds.nearestGap D.eigenvals i))
    (flag : ∀ i∈S,4*M p<est i)
    (sign : ∀ i∈S,‖basisProjector D.X D.W i‖/((2:ℝ)^13*(p.n:ℝ))≤
      ‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖)
    (phase : PhaseChoice p ⟨D.B,E⟩ (outerProduct D.u D.v) F0 A c0 z) :
    potential p (phasePoint p ⟨D.B,E⟩ (outerProduct D.u D.v) F0 z) ≥
      potential p ⟨D.B,E⟩+(paperM p.n p.depth:ℝ)/25 := by
  apply batch_gain p ha D E F0 S A c0 z left right nom mass _ phase
  intro i hi
  exact flag_implies_marked p (NLASpectralBounds.nearestGap_positive_attained_minimum D.eigenvals
    D.hSimple i (NLASpectralBounds.fin_has_other_index p.order i)).1 (upper i hi) (flag i hi) (sign i hi)

end NLARootBatch
end
