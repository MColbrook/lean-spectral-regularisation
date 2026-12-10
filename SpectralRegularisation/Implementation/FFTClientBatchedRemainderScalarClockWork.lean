module

/- Attributed logarithmic adaptation of BatchedRemainderScalarClockWork.lean; original
SHA256 9c51b13e01c7eaf2aed1308529e107052ffac8a3ae9414099e904e961a64b58e. Uses the checked
quotient-FFT clocks at fixed32, a literal linear degree and retained logarithms. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQQuotientRuntimeWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQFixedSchemeClockWork
public import SpectralRegularisation.Implementation.FFTClientBatchedScalarColumnProductRuntimeWork

@[expose] public section

/-! Three actual scalar-product clocks, with one fixed quotient-FFT backend.
Only previously published clock interfaces are reused. No remainder program,
execution witness or total-time premise occurs in these arithmetic bounds.
The linear coefficient E is fixed before all runtime layouts and dimensions.
-/
noncomputable section
set_option autoImplicit false
namespace NLAFFTClientBatchedRemainderScalarClock
open NLAFFTClientBatchedScalarColumnProductData NLAFFTClientBatchedScalarColumnProductExecution
open NLAFFTClientBatchedCoreArbitraryLogScale NLAFFTClientScalarLogBounds

def envelope (n width rhs : ℕ) : ℝ :=
  logSix n*(n:ℝ)*(max (max 1 width) rhs:ℝ)*
    ((1:ℝ)+(max 1 width:ℝ)^(19/50:ℝ))

theorem envelope_ge (n width rhs : ℕ) :
    (n:ℝ)*(max (max 1 width) rhs:ℝ) ≤ envelope n width rhs := by
  have hcube : 1≤logSix n := logSix_ge_one n
  have hsum : 1≤(1:ℝ)+(max 1 width:ℝ)^(19/50:ℝ) := le_add_of_nonneg_right (by positivity)
  have hm : 0 ≤ (n:ℝ)*(max (max 1 width) rhs:ℝ) := by positivity
  calc
    _ ≤ logSix n*((n:ℝ)*(max (max 1 width) rhs:ℝ)) := by
      simpa using mul_le_mul_of_nonneg_right hcube hm
    _ ≤ (logSix n*((n:ℝ)*(max (max 1 width) rhs:ℝ)))*
        ((1:ℝ)+(max 1 width:ℝ)^(19/50:ℝ)) := by
      exact le_mul_of_one_le_right (by positivity) hsum
    _ = envelope n width rhs := by unfold envelope; ring

theorem scalar_clock_absorb (q R : ℕ) (C : ℝ) (hC : 0<C)
    (hClock : ∀ L : Layout,L.keep ≤ 2*L.count+1 → (L.rows≤1 ∨ L.inner≤1) →
      (clock 32 q R L:ℝ) ≤ C*(L.rows+L.inner+1:ℕ)*
        (logSize (L.count+2):ℝ)^5*
        (L.count+2:ℕ))
    (n width rhs : ℕ) (L : Layout) (hc : 0<L.count) (hcN : L.count≤32*n)
    (hKeep : L.keep≤2*L.count+1) (hOne : L.rows≤1 ∨ L.inner≤1)
    (hShape : L.rows+L.inner+1 ≤ 3*(max 1 width+rhs)) :
    (clock 32 q R L:ℝ) ≤ 442368*C*envelope n width rhs := by
  let a : ℝ := (logSize (L.count+2):ℝ)
  have ha : 1≤a := by
    dsimp only [a]
    exact_mod_cast (show 1≤logSize (L.count+2) from (by decide : 1≤8).trans (logSize_ge _))
  have hsq : a^5≤a^6 := pow_le_pow_right₀ ha (by decide)
  have hshape : (L.rows+L.inner+1:ℕ) ≤ (3:ℝ)*(max 1 width+rhs:ℕ) := by
    exact_mod_cast hShape
  have hp := NLAFFTClientBatchedGeneralQQuotientRuntime.count_linear L.count hc
  have hE := NLAFFTClientBatchedCoreArbitraryLogScale.envelope_bound n L.count (max 1 width) rhs hcN
  have hLog : 0≤logSix L.count := by unfold logSix; positivity
  calc
    _ ≤ C*(L.rows+L.inner+1:ℕ)*a^5*
        (L.count+2:ℕ) := hClock L hKeep hOne
    _ ≤ C*(3*(max 1 width+rhs:ℕ))*a^6*(9*(L.count:ℝ)) := by
      gcongr
    _ = 27*C*(logSix L.count*(L.count:ℝ)*(max 1 width+rhs:ℕ)*(1:ℝ)) := by
      unfold logSix; dsimp only [a]; push_cast; ring
    _ ≤ 27*C*(logSix L.count*(L.count:ℝ)*(max 1 width+rhs:ℕ)*
        ((1:ℝ)+(max 1 width:ℝ)^(19/50:ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤27*C)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)
    _ ≤ 27*C*(16384*envelope n width rhs) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [envelope,Nat.cast_add,Nat.cast_max,Nat.cast_one,mul_assoc] using hE
    _ = _ := by ring

theorem fixed_three_clocks (q R : ℕ) (hq : 2≤q) (hRank : q*q≤R)
    (hGap : (R:ℝ)<(q:ℝ)^(119/50:ℝ)) (E : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (n width rhs : ℕ) (L0 L1 L2 : Layout),0<n → width≤16*n →
      L0.rows=1 → L0.inner=width → L0.count=n → L0.keep≤2*L0.count+1 →
      L1.rows=rhs → L1.inner=1 → L1.count=2*n-1 → L1.keep≤2*L1.count+1 →
      L2.rows=rhs → L2.inner=1 → L2.count=2*n-1 → L2.keep≤2*L2.count+1 →
      ((clock 32 q R L0+clock 32 q R L1+clock 32 q R L2+
        E*((width+rhs+1)*n):ℕ):ℝ) ≤ C*envelope n width rhs := by
  obtain ⟨C,hC,hClock⟩ := NLAFFTClientBatchedScalarColumnProductRuntime.clock_bound_one_side q R hq hRank hGap
  have hFixed := hClock 32
  refine ⟨1327104*C+3*E,by positivity,?_⟩
  intro n width rhs L0 L1 L2 hn _hWidth h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23
  have hW : 1≤max 1 width := Nat.le_max_left _ _
  have hw : width≤max 1 width := Nat.le_max_right _ _
  have h0 := scalar_clock_absorb q R C hC hFixed n width rhs L0
    (by omega) (by omega) h03 (Or.inl (by omega)) (by omega)
  have h1 := scalar_clock_absorb q R C hC hFixed n width rhs L1
    (by omega) (by omega) h13 (Or.inr (by omega)) (by omega)
  have h2 := scalar_clock_absorb q R C hC hFixed n width rhs L2
    (by omega) (by omega) h23 (Or.inr (by omega)) (by omega)
  have hH : 1≤max (max 1 width) rhs := le_trans hW (Nat.le_max_left _ _)
  have hwh : width≤max (max 1 width) rhs := le_trans hw (Nat.le_max_left _ _)
  have hrh : rhs≤max (max 1 width) rhs := Nat.le_max_right _ _
  have hpad : width+rhs+1≤3*max (max 1 width) rhs := by omega
  have hpadR : (((width+rhs+1)*n:ℕ):ℝ)≤3*((n:ℝ)*(max (max 1 width) rhs:ℝ)) := by
    have h := Nat.mul_le_mul_right n hpad
    exact_mod_cast (show (width+rhs+1)*n≤3*(n*max (max 1 width) rhs) by nlinarith only [h])
  have hpadE : (E:ℝ)*(((width+rhs+1)*n:ℕ):ℝ)≤3*E*envelope n width rhs := by
    calc
      _ ≤ (E:ℝ)*(3*((n:ℝ)*(max (max 1 width) rhs:ℝ))) := mul_le_mul_of_nonneg_left hpadR (by positivity)
      _ ≤ (E:ℝ)*(3*envelope n width rhs) := by gcongr; exact envelope_ge n width rhs
      _ = _ := by ring
  calc
    _ = (clock 32 q R L0:ℝ)+(clock 32 q R L1:ℝ)+
        (clock 32 q R L2:ℝ)+(E:ℝ)*(((width+rhs+1)*n:ℕ):ℝ) := by
      push_cast; ring
    _ ≤ 3*(442368*C*envelope n width rhs)+3*E*envelope n width rhs := by
      linarith only [h0,h1,h2,hpadE]
    _ = _ := by ring

theorem exists_shared_scheme_three_clocks (E : ℕ) :
    ∃ q R : ℕ,∃ scheme : NLAFixedRankMatrix.Scheme q R,∃ C : ℝ,
      2≤q ∧ q*q≤R ∧ (R:ℝ)<(q:ℝ)^(119/50:ℝ) ∧ 0<C ∧
      ∀ (n width rhs : ℕ) (L0 L1 L2 : Layout),0<n → width≤16*n →
        L0.rows=1 → L0.inner=width → L0.count=n → L0.keep≤2*L0.count+1 →
        L1.rows=rhs → L1.inner=1 → L1.count=2*n-1 → L1.keep≤2*L1.count+1 →
        L2.rows=rhs → L2.inner=1 → L2.count=2*n-1 → L2.keep≤2*L2.count+1 →
        ((clock 32 q R L0+clock 32 q R L1+clock 32 q R L2+
          E*((width+rhs+1)*n):ℕ):ℝ) ≤ C*envelope n width rhs := by
  obtain ⟨q,R,scheme,Cp,Cl,hq,hRank,hGap,_hCp,_hCl,_hp,_hl⟩ :=
    NLAFFTClientBatchedGeneralQFixedSchemeClock.exists_shared_scheme_rates
  obtain ⟨C,hC,h⟩ := fixed_three_clocks q R hq hRank hGap E
  exact ⟨q,R,scheme,C,hq,hRank,hGap,hC,h⟩

end NLAFFTClientBatchedRemainderScalarClock
end
