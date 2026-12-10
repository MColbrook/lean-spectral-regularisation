module

/- Attributed source port of BatchedCoreArbitraryOrderBoundsWork; original pinned source SHA256 66da9e602f10a0b888454674afee8b28fa73a71dcaddee2143a1a8f5b50a5bab. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreArbitraryOrderSelectionWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreArbitraryScaleWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreArbitraryOrderBounds
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreArbitraryOrderSelection

theorem ceil_order_upper (Q : ℕ) : 2^(Nat.clog 2 Q)<2*max 1 Q := by
  by_cases hQ : Q ≤ 1
  · rw [Nat.clog_of_right_le_one hQ 2,pow_zero,Nat.max_eq_left hQ]
    decide
  · have hQ' : 1<Q := by omega
    have hp:=Nat.clog_pos (by decide : 1<(2:ℕ)) hQ'
    have hPred:=Nat.pow_pred_clog_lt_self (by decide : 1<(2:ℕ)) hQ'
    have he : 2^(Nat.clog 2 Q)=2*2^((Nat.clog 2 Q).pred) := by
      conv_lhs => rw [←Nat.succ_pred_eq_of_pos hp,pow_succ]
      ring
    rw [he,Nat.max_eq_right (by omega)]
    omega

theorem order_bounds (L : Layout) :
    L.halfPrecision ≤ precision L ∧ L.alpha ≤ precision L ∧ 0<precision L ∧
      precision L<2*max 1 (max L.halfPrecision L.alpha) ∧ depth L ≤ precision L := by
  have hp:=Nat.le_pow_clog (by decide : 1<(2:ℕ)) (max L.halfPrecision L.alpha)
  refine ⟨(Nat.le_max_left _ _).trans hp,(Nat.le_max_right _ _).trans hp,?_,
    ceil_order_upper _,?_⟩
  · dsimp only [precision]
    positivity
  · exact NLAFFTClientBatchedCoreStoppedSchedule.depth_reservation (depth L)

theorem order_linear (L : Layout) (hn : 0<L.halfPrecision) (ha : L.alpha ≤ 16*L.halfPrecision) :
    precision L ≤ 32*L.halfPrecision :=
  (NLABatchedCoreDyadicOrder.computed_order_linear L.halfPrecision L.alpha (precision L) hn ha
    (order_bounds L).2.2.2.1).le

end NLAFFTClientBatchedCoreArbitraryOrderBounds
