module

public import SpectralRegularisation.Implementation.RootTerminalLoopSpectrumWork
public import SpectralRegularisation.Implementation.RootTerminalLoopScanWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionDepthWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootRecurrentSelector NLARootLiteralFirstSelection NLAMatrixVectorNormBridge NLAIndividualReferenceSelector
open scoped Matrix.Norms.L2Operator

theorem loop_selector_depth {p : Parameters} {A base trial proxy : CMatrix p.n} {j : ℕ} {b r scan : MachineState}
    (seed : TerminalSeed p A base) (h : TerminalLedger p base j ⟨physicalB p.n b,physicalE p.n b⟩)
    (m : Materialized p trial proxy b) (fit : InstalledNorms p b) (result : LoopScan p b r scan)
    (rad : r.registers 114000=p.radius) : depth r≤2048*p.n*p.L+2 := by
  obtain ⟨w,scale,dist⟩:=loop_spectral_bounds seed h m fit
  have H1 : 1≤H p:=by unfold H;exact one_le_pow₀ (by norm_num)
  have Hp : 0<H p:=by linarith
  have dy : (2:ℝ)^(referenceGapBits p)≤H p:=by
    apply le_trans _ scale
    apply pow_le_pow_right₀ (by norm_num)
    have one : 1≤2*p.n:=by have:=p.order;omega
    have mul:=Nat.mul_le_mul_left (referenceGapBits p) one
    unfold referenceInverseBits
    omega
  have delta : p.delta^2≤1:=by nlinarith only [p.delta_positive,p.delta_half]
  have radius : p.radius^2≤1:=(radius_square_coarse p).trans
    ((div_le_one (by positivity)).2 (delta.trans (by norm_num)))
  have F (i : Fin p.n) : ‖basisProjector (physicalX p.n b) (physicalW p.n b) i‖≤H p := by
    have eq : basisProjector (physicalX p.n b) (physicalW p.n b) i=
        columnMatrix (physicalX p.n b) i*rowMatrix (physicalW p.n b) i:=by
      ext k l
      simp [Matrix.mul_apply,columnMatrix,rowMatrix]
    rw [eq]
    have prod:=mul_le_mul (fit.columns i).2 ((matrix_row_norm_le (physicalW p.n b) i).trans (w.trans scale))
      (norm_nonneg (rowMatrix (physicalW p.n b) i)) zero_le_one
    exact (Matrix.l2_opNorm_mul _ _).trans (by simpa only [one_mul] using prod)
  have scoreCap (i : Fin p.n) : score r i≤(H p)^6:=by
    obtain ⟨positive,⟨k,ne,hit⟩,_⟩:=NLASpectralBounds.nearestGap_positive_attained_minimum (physicalValues p.n b)
      m.injective i (NLASpectralBounds.fin_has_other_index p.order i)
    have low : (H p)⁻¹≤NLASpectralBounds.nearestGap (physicalValues p.n b) i:=by
      rw [hit]
      exact (inv_anti₀ (by positivity) dy).trans (dist i k ne.symm)
    have inv : (NLASpectralBounds.nearestGap (physicalValues p.n b) i)⁻¹≤H p:=by
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr Hp) low
    rw [result.scores i,div_eq_mul_inv]
    calc
      _ ≤ ((H p)*(H p))^2 := pow_le_pow_left₀ (by positivity) (mul_le_mul (F i) inv (inv_nonneg.mpr positive.le) Hp.le) _
      _ = (H p)^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ H1 (by decide)
  have hN : (1:ℝ)≤p.n:=by exact_mod_cast (show 1≤p.n by have:=p.order;omega)
  have den : (1:ℝ)≤2^32*(p.n:ℝ)^2:=one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hN)
  have caps (i : ℕ) (hi : i∈List.range (r.indices 0)) : ratioSq r i≤(H p)^6:=by
    have valid : i<p.n:=result.raw_dimension ▸ List.mem_range.mp hi
    let idx : Fin p.n:=⟨i,valid⟩
    have nonneg : 0≤score r i:=by change 0≤score r idx;rw [result.scores];positivity
    have num : p.radius^2*score r i≤(H p)^6:=by simpa only [one_mul] using mul_le_mul radius (scoreCap idx) nonneg zero_le_one
    unfold ratioSq
    rw [result.raw_dimension,rad]
    exact (div_le_iff₀ (zero_lt_one.trans_le den)).2 (num.trans (le_mul_of_one_le_right (by positivity) den))
  exact depth_from_H6 p _ (fold_max_upper _ _ _ _ (one_le_pow₀ H1) caps)
#print axioms loop_selector_depth
end NLARootTerminalContinuation
end

