module

public import SpectralRegularisation.Implementation.BatchedCoreStoppedTailRateWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreStoppedClosedRate
open NLABatchedCoreTwoProductData NLABatchedCoreStoppedRateEnvelope
open NLABatchedCoreStoppedFixedSquareMass NLABatchedCoreStoppedTailRate NLABatchedCoreStoppedRoot

def closedEnvelope (L : Layout) (omega : ℝ) : ℝ :=
  ((Nat.clog 2 (L.halfPrecision+2):ℝ)+8)^3*(L.halfPrecision:ℝ)*
    (width L:ℝ)*powerFactor L omega

theorem root_from_square (q R : ℕ) (omega C : ℝ) (hC : 0<C)
    (hSquare : ∀ (g H n G : ℕ),0<g → 0<H → g*H ≤ n → g ≤ G →
      (NLABatchedCoreStoppedGridClock.squareBudget (2^16) q R g H:ℝ) ≤ C*logFactor n*
        ((g:ℝ)*(n:ℝ)*((n:ℝ)^(1/16:ℝ)+(G:ℝ)^(omega-2))))
    (L : Layout) (depth : ℕ) (hDepth : L.halfPrecision=2^depth)
    (ha : L.alpha ≤ L.halfPrecision) (hw : L.weightCount ≤ L.halfPrecision) :
    (rootClock (2^16) q R L depth:ℝ) ≤ (15*C+10033)*closedEnvelope L omega := by
  have hn : 0<L.halfPrecision := by rw [hDepth];positivity
  have ht:=tailClock_bound q R omega C hC hSquare L ha hw depth
    0 1 L.shift L.left L.right (by decide) (by simpa only [Nat.one_mul] using hDepth.symm)
      (Nat.le_max_left 1 L.alpha)
  have h1:=(envelope_ge L omega hn).2
  have hE : 0 ≤ envelope L omega := le_trans (by norm_num) h1
  have hd : (1:ℝ) ≤ (depth+1:ℕ) := by exact_mod_cast Nat.le_add_left 1 depth
  have hDE : 1 ≤ (depth+1:ℕ)*envelope L omega := by nlinarith only [h1,hd]
  have hLog : depth+1 ≤ Nat.clog 2 (L.halfPrecision+2)+8 := by
    have hl:=Nat.clog_mono_right 2 (show L.halfPrecision ≤ L.halfPrecision+2 by omega)
    have he : Nat.clog 2 L.halfPrecision=depth := by rw [hDepth,Nat.clog_pow 2 depth (by decide)]
    rw [he] at hl
    omega
  have hLog' : ((depth+1:ℕ):ℝ) ≤ (Nat.clog 2 (L.halfPrecision+2):ℝ)+8 := by exact_mod_cast hLog
  have hD : 0 ≤ 15*C+10033 := by linarith
  calc
    _ = 33+(NLABatchedCoreStoppedLoop.tailClock (2^16) q R L depth 0 1 L.shift L.left L.right:ℝ) := by
      simp only [rootClock,Nat.cast_add,Nat.cast_ofNat]
    _ ≤ 33+(depth+1:ℕ)*(15*C+10000)*envelope L omega := by linarith only [ht]
    _ ≤ (15*C+10033)*(depth+1:ℕ)*envelope L omega := by nlinarith only [hDE]
    _ ≤ (15*C+10033)*((Nat.clog 2 (L.halfPrecision+2):ℝ)+8)*envelope L omega := by gcongr
    _ = _ := by dsimp only [closedEnvelope,envelope,logFactor];ring

theorem fixed_root_clock (q R : ℕ) (hq : 2 ≤ q) (hRank : q*q ≤ R)
    (hGap : (R:ℝ)<(q:ℝ)^(119/50:ℝ)) :
    ∃ omega C : ℝ,2<omega ∧ omega<(119/50:ℝ) ∧ 0<C ∧
      ∀ (L : Layout) (depth : ℕ),L.halfPrecision=2^depth →
        L.alpha ≤ L.halfPrecision → L.weightCount ≤ L.halfPrecision →
          (rootClock (2^16) q R L depth:ℝ) ≤ C*closedEnvelope L omega := by
  obtain ⟨omega,C,ho,hu,hC,hSquare⟩:=fixed_square_mass q R hq hRank hGap
  exact ⟨omega,15*C+10033,ho,hu,by positivity,fun L d hd ha hw =>
    root_from_square q R omega C hC hSquare L d hd ha hw⟩

theorem exists_fixed_root_clock :
    ∃ q R : ℕ,∃ scheme : NLAFixedRankMatrix.Scheme q R,2 ≤ q ∧ q*q ≤ R ∧
      ∃ omega C : ℝ,2<omega ∧ omega<(119/50:ℝ) ∧ 0<C ∧
        ∀ (L : Layout) (depth : ℕ),L.halfPrecision=2^depth →
          L.alpha ≤ L.halfPrecision → L.weightCount ≤ L.halfPrecision →
            (rootClock (2^16) q R L depth:ℝ) ≤ C*closedEnvelope L omega := by
  obtain ⟨q,R,hq,hr,hGap,⟨scheme⟩⟩:=NLAFastRationalScheme.exists_fast_rational_scheme
  have hRank : q*q ≤ R := by simpa only [pow_two] using hr
  obtain ⟨omega,C,ho,hu,hC,hBound⟩:=fixed_root_clock q R hq hRank hGap
  exact ⟨q,R,scheme,hq,hRank,omega,C,ho,hu,hC,hBound⟩

end NLABatchedCoreStoppedClosedRate
