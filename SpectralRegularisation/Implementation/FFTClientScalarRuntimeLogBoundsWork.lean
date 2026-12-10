module

/- Integer cost bounds for the executed quotient-FFT polynomial clients.
   These statements include zero point counts and retain explicit powers
   of a ceiling logarithm.  No numerical execution principle is used. -/
public import SpectralRegularisation.Implementation.FFTClientTreeLoopLogBoundsWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialInterpolationExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarRuntimeLogBounds
open NLAFFTClientScalarLogBounds NLAFFTClientTreeLoopLogBounds

def treeConstant : ℕ := 16*productLevelConstant+102
def weightedConstant : ℕ := treeConstant+16*weightedLevelConstant+99
def multipointConstant : ℕ := treeConstant+divisionConstant+32*remainderLevelConstant+138
def interpolationConstant : ℕ := treeConstant+weightedConstant+256*multipointConstant+127

theorem logSize_scale_eight (R n : ℕ) (hR : R ≤ 8*n) : logSize R ≤ 2*logSize n := by
  have hn := Nat.le_pow_clog (by decide : 1 < 2) (n+2)
  have hbound : R+2 ≤ 2^(Nat.clog 2 (n+2)+3) := by
    rw [pow_add]
    norm_num
    omega
  have hc := Nat.clog_le_of_le_pow hbound
  unfold logSize
  omega

theorem polylog_mono (a b p : ℕ) (hab : a ≤ b) :
    a*(logSize a)^p ≤ b*(logSize b)^p := by
  have hl := logSize_mono a b hab
  gcongr

theorem polylog_scaled (a n p : ℕ) (ha : a ≤ 8*n) :
    a*(logSize a)^p ≤ (8*2^p)*n*(logSize n)^p := by
  have hl := logSize_scale_eight a n ha
  calc
    _ ≤ (8*n)*(2*logSize n)^p := by gcongr
    _ = _ := by rw [mul_pow]; ring

theorem padded_bounds (m n : ℕ) (hm : m+1 ≤ n) :
    2^Nat.clog 2 m ≤ 2*n ∧ Nat.clog 2 m ≤ logSize n := by
  have hpad := NLAFFTClientPolynomialMultipoint.paddedCount_upper m
  change 2^Nat.clog 2 m < 2*max 1 m at hpad
  have hmax : max 1 m ≤ n := by omega
  have hlog := Nat.clog_mono_right 2 (show m ≤ n+2 by omega)
  constructor
  · omega
  · unfold logSize; omega

theorem loop_main_three (C K n : ℕ) (hpad : 2^K ≤ 2*n) (hK : K ≤ logSize n) :
    K*C*(2^K)*(logSize (2^K))^3 ≤ 16*C*n*(logSize n)^4 := by
  have hl := logSize_scale_two (2^K) n hpad
  calc
    _ ≤ logSize n*C*(2*n)*(2*logSize n)^3 := by gcongr
    _ = _ := by ring

theorem loop_main_four (C K n : ℕ) (hpad : 2^K ≤ 2*n) (hK : K ≤ logSize n) :
    K*C*(2^K)*(logSize (2^K))^4 ≤ 32*C*n*(logSize n)^5 := by
  have hl := logSize_scale_two (2^K) n hpad
  calc
    _ ≤ logSize n*C*(2*n)*(2*logSize n)^4 := by gcongr
    _ = _ := by ring

theorem linear_bound (a b c K L n p : ℕ) (hn : 0 < n) (hp : 1 ≤ p)
    (hK : K ≤ logSize n) (hL : L ≤ 2*n) :
    a*K+b*L+c ≤ (a+2*b+c)*n*(logSize n)^p := by
  let V := n*(logSize n)^p
  have hJ : 1 ≤ logSize n := (by decide : 1 ≤ 8).trans (logSize_ge n)
  have hpow : 1 ≤ (logSize n)^p := by simpa only [one_pow] using Nat.pow_le_pow_left hJ p
  have hJpow : logSize n ≤ (logSize n)^p := by
    simpa only [pow_one] using Nat.pow_le_pow_right hJ hp
  have hnV : n ≤ V := by dsimp only [V]; nlinarith only [hpow]
  have hJV : logSize n ≤ V := by dsimp only [V]; nlinarith only [hJpow,hn]
  have hone : 1 ≤ V := by omega
  have hKV : K ≤ V := hK.trans hJV
  have hLV : L ≤ 2*V := by omega
  have ha := Nat.mul_le_mul_left a hKV
  have hb := Nat.mul_le_mul_left b hLV
  have hc : c ≤ c*V := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left c hone
  calc
    _ ≤ a*V+b*(2*V)+c*V := by nlinarith only [ha,hb,hc]
    _ = _ := by dsimp only [V]; ring

theorem tree_bound (k m : ℕ) :
    NLAFFTClientPolynomialProductTreeRootExecution.treeClock k m ≤
      treeConstant*(m+2)*(logSize (m+2))^4 := by
  let K := Nat.clog 2 m
  let n := m+2
  obtain ⟨hpad,hK⟩ := padded_bounds m n (by dsimp only [n]; omega)
  change 2^K ≤ 2*n at hpad
  change K ≤ logSize n at hK
  have hloop := product_loop k K K 0 (by omega)
  have hmain := loop_main_three productLevelConstant K n hpad hK
  have hlinear := linear_bound 5 27 43 K (2^K) n 4 (by dsimp only [n]; omega)
    (by decide) hK hpad
  change 3*K+27*(2^K)+42+NLAFFTClientPolynomialProductTreeRootLoop.loopClock k K 0 K ≤ _
  change _ ≤ treeConstant*n*(logSize n)^4
  unfold treeConstant
  nlinarith only [hloop,hmain,hlinear]

theorem weighted_bound (k m : ℕ) :
    NLAFFTClientPolynomialWeightedTreeExecution.treeClock k m ≤
      weightedConstant*(m+2)*(logSize (m+2))^4 := by
  let K := Nat.clog 2 m
  let n := m+2
  obtain ⟨hpad,hK⟩ := padded_bounds m n (by dsimp only [n]; omega)
  change 2^K ≤ 2*n at hpad
  change K ≤ logSize n at hK
  have htree := tree_bound k m
  change _ ≤ treeConstant*n*(logSize n)^4 at htree
  have hloop := weighted_loop k K K 0 (by omega)
  have hmain := loop_main_three weightedLevelConstant K n hpad hK
  have hlinear := linear_bound 2 27 43 K (2^K) n 4 (by dsimp only [n]; omega)
    (by decide) hK hpad
  change NLAFFTClientPolynomialProductTreeRootExecution.treeClock k m+27*(2^K)+42+
    NLAFFTClientPolynomialWeightedTreeLoop.loopClock k K 0 K ≤ _
  change _ ≤ weightedConstant*n*(logSize n)^4
  unfold weightedConstant
  nlinarith only [htree,hloop,hmain,hlinear]

theorem multipoint_bound (k N m : ℕ) :
    NLAFFTClientPolynomialMultipointExecution.multipointClock k N m ≤
      multipointConstant*(N+m+4)*(logSize (N+m+4))^5 := by
  let K := Nat.clog 2 m
  let S := N+m+4
  let U := N+2^K+2
  obtain ⟨hpad,hK⟩ := padded_bounds m S (by dsimp only [S]; omega)
  change 2^K ≤ 2*S at hpad
  change K ≤ logSize S at hK
  have hS : 0 < S := by dsimp only [S]; omega
  have hU : U ≤ 4*S := by dsimp only [U,S] at *; omega
  have ht := tree_bound k m
  have hmono := polylog_mono (m+2) S 4 (by dsimp only [S]; omega)
  have hp : (logSize S)^4 ≤ (logSize S)^5 :=
    Nat.pow_le_pow_right ((by decide : 1 ≤ 8).trans (logSize_ge S)) (by decide)
  have htree : NLAFFTClientPolynomialProductTreeRootExecution.treeClock k m ≤
      treeConstant*S*(logSize S)^5 := by
    calc
      _ ≤ treeConstant*((m+2)*(logSize (m+2))^4) := by simpa only [Nat.mul_assoc] using ht
      _ ≤ treeConstant*(S*(logSize S)^4) := Nat.mul_le_mul_left _ hmono
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (treeConstant*S) hp
  have hdiv := division_relative k U S hS hU
  have hdivision : NLAFFTClientPolynomialRemainderUniformClock.uniformDivisionClock k U ≤
      divisionConstant*S*(logSize S)^5 := hdiv.trans (Nat.mul_le_mul_left (divisionConstant*S) hp)
  have hloop := remainder_loop k K K 0 (by omega)
  have hmain := loop_main_four remainderLevelConstant K S hpad hK
  have hlinear := linear_bound 2 19 98 K (2^K) S 5 hS (by decide) hK hpad
  change NLAFFTClientPolynomialProductTreeRootExecution.treeClock k m+
    NLAFFTClientPolynomialRemainderUniformClock.uniformDivisionClock k U+19*(2^K)+97+
    NLAFFTClientPolynomialMultipointLoop.loopClock k K 0 K ≤ _
  change _ ≤ multipointConstant*S*(logSize S)^5
  unfold multipointConstant
  nlinarith only [htree,hdivision,hloop,hmain,hlinear]

theorem interpolation_bound (k m : ℕ) :
    NLAFFTClientPolynomialInterpolationExecution.interpolationClock k m ≤
      interpolationConstant*(m+4)*(logSize (m+4))^5 := by
  let K := Nat.clog 2 m
  let S := m+4
  obtain ⟨hpad,hK⟩ := padded_bounds m S (by dsimp only [S]; omega)
  change 2^K ≤ 2*S at hpad
  change K ≤ logSize S at hK
  have hS : 0 < S := by dsimp only [S]; omega
  have hmono := polylog_mono (m+2) S 4 (by dsimp only [S]; omega)
  have hp : (logSize S)^4 ≤ (logSize S)^5 :=
    Nat.pow_le_pow_right ((by decide : 1 ≤ 8).trans (logSize_ge S)) (by decide)
  have htree : NLAFFTClientPolynomialProductTreeRootExecution.treeClock k m ≤
      treeConstant*S*(logSize S)^5 := by
    apply (tree_bound k m).trans
    calc
      _ = treeConstant*((m+2)*(logSize (m+2))^4) := by ring
      _ ≤ treeConstant*(S*(logSize S)^4) := Nat.mul_le_mul_left _ hmono
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (treeConstant*S) hp
  have hweighted : NLAFFTClientPolynomialWeightedTreeExecution.treeClock k m ≤
      weightedConstant*S*(logSize S)^5 := by
    apply (weighted_bound k m).trans
    calc
      _ = weightedConstant*((m+2)*(logSize (m+2))^4) := by ring
      _ ≤ weightedConstant*(S*(logSize S)^4) := Nat.mul_le_mul_left _ hmono
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (weightedConstant*S) hp
  have hmultipoint := multipoint_bound k (2^K) m
  have hscale := polylog_scaled (2^K+m+4) S 5 (by dsimp only [S] at *; omega)
  have hmult : NLAFFTClientPolynomialMultipointExecution.multipointClock k (2^K) m ≤
      (256*multipointConstant)*S*(logSize S)^5 := by
    apply hmultipoint.trans
    calc
      _ = multipointConstant*((2^K+m+4)*(logSize (2^K+m+4))^5) := by ring
      _ ≤ multipointConstant*((8*2^5)*S*(logSize S)^5) := Nat.mul_le_mul_left _ hscale
      _ = _ := by ring
  have hpow : 1 ≤ (logSize S)^5 := by
    simpa only [one_pow] using Nat.pow_le_pow_left ((by decide : 1 ≤ 8).trans (logSize_ge S)) 5
  have hnV : S ≤ S*(logSize S)^5 := by nlinarith only [hpow]
  have hone : 1 ≤ S*(logSize S)^5 := by omega
  have hm : m ≤ S := by dsimp only [S]; omega
  have hlinear : 13*(2^K)+31*m+70 ≤ 127*S*(logSize S)^5 := by
    nlinarith only [hpad,hm,hnV,hone]
  change NLAFFTClientPolynomialProductTreeRootExecution.treeClock k m+
    NLAFFTClientPolynomialMultipointExecution.multipointClock k (2^K) m+
    NLAFFTClientPolynomialWeightedTreeExecution.treeClock k m+13*(2^K)+31*m+70 ≤ _
  change _ ≤ interpolationConstant*S*(logSize S)^5
  unfold interpolationConstant
  nlinarith only [htree,hmult,hweighted,hlinear]

end NLAFFTClientScalarRuntimeLogBounds
