module

public import SpectralRegularisation.Implementation.FastL1NearestWork
public import SpectralRegularisation.Implementation.RootBatchExactScoreWork
public import SpectralRegularisation.Implementation.RootBatchTaxicabRatioWork

@[expose] public section

/-! Interpret the output words of the four physical nearest-neighbour sweeps
as batch scores for the selected resolvent vectors. The machine statements
reuse NLAFastL1RawRoot.rawProgram_correct. The spectral estimates reuse
NLARootBatch.projector_pairing_identity and the source resolvent bounds. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate
  NLAResolventTrueVectors NLAResolventVectorAccuracy NLASpectralBounds
open scoped Matrix.Norms.L2Operator

def taxicabScore {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ)
    (pick : Selected D z) (i : Fin n) (gapWord : ℝ) : ℝ :=
  ‖sourceRight D (z i) (pick.rc i)‖ * ‖sourceLeft D (z i) (pick.lr i)‖ /
    (‖sourcePairing D (z i) (pick.rc i) (pick.lr i)‖ * gapWord)

theorem taxicab_score_accuracy {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ)
    (pick : Selected D z) (near : ∀ i, ‖z i - D.μ i‖ ≤ D.H⁻¹^(60*n))
    (inj : Function.Injective z) (mem : ℕ → ℝ) (src : ℕ)
    (words : ∀ i : Fin n, NLAPolynomialDegree.readComplex mem src i.val = z i) (i : Fin n) :
    let d := NLAFastL1Nearest.gap n mem src i.val
    0 < d ∧ trueRatio D i / 4 ≤ taxicabScore D z pick i d ∧
      taxicabScore D z pick i d ≤ 4 * trueRatio D i := by
  dsimp only
  obtain ⟨_, _, rx, ly, _, pc⟩ := source_resolvent_vector_accuracy D i (z i) (near i)
    (pick.rr i) (pick.rc i) (pick.lr i) (pick.lc i) (pick.rightMax i) (pick.leftMax i)
  have ev := selected_true_eigenvectors D i (z i) (near i) (pick.rr i) (pick.rc i)
    (pick.lr i) (pick.lc i) (pick.rightMax i) (pick.leftMax i)
  have pairing := selected_true_pairing_lower D i (z i) (near i) (pick.rr i) (pick.rc i)
    (pick.lr i) (pick.lc i) (pick.rightMax i) (pick.leftMax i)
  have pp : 0 < ‖sourcePairing D (D.μ i) (pick.rc i) (pick.lr i)‖ :=
    (pow_pos (inv_pos.mpr (by linarith [D.H_large] : 0 < D.H)) (18*n)).trans_le pairing
  have gp := (nearestGap_positive_attained_minimum D.μ (current_roots_injective D) i
    (fin_has_other_index D.dimension i)).1
  have geom := NLAFastL1Nearest.squared_gap_comparison n D.dimension mem src i.val i.isLt
  rw [raw_gap_eq_square D.dimension mem src z words inj i] at geom
  have convertWindow {a b : ℝ} (h : withinQuarter a b) : 3*b/4 ≤ a ∧ a ≤ 5*b/4 := by
    constructor <;> linarith only [h.1, h.2]
  obtain ⟨el, eu⟩ := convertWindow (nearest_quarter D z near inj i)
  obtain ⟨gl, gu⟩ := taxicab_gap_quarter_window gp (NLAFastL1Nearest.gap_nonnegative n mem src i.val)
    el eu geom.1 geom.2
  obtain ⟨xl, xu⟩ := convertWindow (small_error_quarter D.dimension (norm_nonneg _) rx)
  obtain ⟨yl, yu⟩ := convertWindow (small_error_quarter D.dimension (norm_nonneg _) ly)
  obtain ⟨pl, pu⟩ := convertWindow (small_error_quarter D.dimension (norm_nonneg _) pc)
  have ratio := taxicab_ratio_four (norm_pos_iff.mpr ev.1) (norm_pos_iff.mpr ev.2.1) pp gp
    xl xu yl yu pl pu gl gu
  have ident : ‖sourceRight D (D.μ i) (pick.rc i)‖ * ‖sourceLeft D (D.μ i) (pick.lr i)‖ /
      (‖sourcePairing D (D.μ i) (pick.rc i) (pick.lr i)‖ * nearestGap D.μ i) = trueRatio D i := by
    rw [projector_pairing_identity D z pick i (near i), mul_div_mul_left _ _ pp.ne']
    rfl
  refine ⟨by linarith only [gl, gp], ?_⟩
  rw [← ident]
  exact ratio

theorem executed_taxicab_scores {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ)
    (pick : Selected D z) (near : ∀ i, ‖z i - D.μ i‖ ≤ D.H⁻¹^(60*n))
    (inj : Function.Injective z) (a : MachineState) (pc : a.pc = 0) (dim : a.indices 0 = n)
    (span : a.indices 114001 + 2*n ≤ a.indices 31)
    (words : ∀ i : Fin n, NLAPolynomialDegree.readComplex a.memory (a.indices 114001) i.val = z i) :
    ∃ t f, execute NLAFastL1RawProgram.rawProgram t a = some f ∧
      Halted NLAFastL1RawProgram.rawProgram f ∧ t ≤ 5000*(n+1)*(Nat.clog 2 (n+1)+1) ∧
      f.indices 114300 = a.indices 31 ∧ f.indices 31 = a.indices 31 + 128*n ∧
      (∀ i : Fin n, let d := f.memory (f.indices 114300+i.val)
        0 < d ∧ trueRatio D i / 4 ≤ taxicabScore D z pick i d ∧
          taxicabScore D z pick i d ≤ 4 * trueRatio D i) ∧
      (∀ x, x < a.indices 31 ∨ f.indices 31 ≤ x → f.memory x = a.memory x) ∧
      (∀ j, j ≠ 31 → (j < 114300 ∨ 115000 ≤ j) → f.indices j = a.indices j) ∧
      (∀ j, 24 ≤ j → f.registers j = a.registers j) := by
  obtain ⟨t, f, run, halt, clock, base, frontier, results, frame, indices, reals⟩ :=
    NLAFastL1RawRoot.rawProgram_correct a pc (dim ▸ D.dimension) (dim ▸ span)
  rw [dim] at clock frontier results
  refine ⟨t, f, run, halt, clock, base, frontier, ?_, frame, indices, reals⟩
  intro i
  dsimp only
  rw [results i.val i.isLt]
  exact taxicab_score_accuracy D z pick near inj a.memory (a.indices 114001) words i

end NLARootBatch
end
