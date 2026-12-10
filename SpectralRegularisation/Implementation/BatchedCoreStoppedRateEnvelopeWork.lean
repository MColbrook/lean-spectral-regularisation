module

public import SpectralRegularisation.Implementation.BatchedCoreStoppedFixedSquareMassWork
public import SpectralRegularisation.Implementation.BatchedCoreStoppedTileMassWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreStoppedRateEnvelope
open NLAThinProductBlocking NLABatchedCoreTwoProductData NLABatchedCoreStoppedFixedSquareMass

def channelCap (L : Layout) : ℕ := max 1 L.alpha
def width (L : Layout) : ℕ := channelCap L+L.beta
def powerFactor (L : Layout) (omega : ℝ) : ℝ :=
  (L.halfPrecision:ℝ)^(1/16:ℝ)+(channelCap L:ℝ)^(omega-2)
def envelope (L : Layout) (omega : ℝ) : ℝ :=
  logFactor L.halfPrecision*(L.halfPrecision:ℝ)*(width L:ℝ)*powerFactor L omega

theorem envelope_ge (L : Layout) (omega : ℝ) (hn : 0<L.halfPrecision) :
    (L.halfPrecision:ℝ)*(width L:ℝ) ≤ envelope L omega ∧ 1 ≤ envelope L omega := by
  have hn' : (1:ℝ) ≤ L.halfPrecision := by exact_mod_cast hn
  have hw : 1 ≤ width L := (Nat.le_max_left 1 L.alpha).trans (Nat.le_add_right _ _)
  have hw' : (1:ℝ) ≤ width L := by exact_mod_cast hw
  have hF : 1 ≤ logFactor L.halfPrecision := by
    have hc : (0:ℝ) ≤ Nat.clog 2 (L.halfPrecision+2) := Nat.cast_nonneg _
    dsimp only [logFactor]
    nlinarith only [hc]
  have hP : 1 ≤ powerFactor L omega := by
    have hFirst:=Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ (1/16:ℝ))
    have hSecond : (0:ℝ) ≤ (channelCap L:ℝ)^(omega-2) := by positivity
    dsimp only [powerFactor]
    linarith only [hFirst,hSecond]
  have he : (L.halfPrecision:ℝ)*(width L:ℝ) ≤ envelope L omega := by
    calc
      _ = (1:ℝ)*(L.halfPrecision:ℝ)*(width L:ℝ)*1 := by ring
      _ ≤ _ := by dsimp only [envelope];gcongr
  have hNW : (1:ℝ) ≤ (L.halfPrecision:ℝ)*(width L:ℝ) := by nlinarith only [hn',hw']
  exact ⟨he,hNW.trans he⟩

theorem weighted_bound (c g n W t : ℕ) (C F Z S : ℝ) (hC : 0 ≤ C) (hF : 0 ≤ F) (hZ : 0 ≤ Z)
    (hCover : c*g ≤ t*W) (hS : S ≤ C*F*((g:ℝ)*(n:ℝ)*Z)) :
    (c:ℝ)*S ≤ (t:ℝ)*C*F*((n:ℝ)*(W:ℝ)*Z) := by
  have hc : (c:ℝ)*(g:ℝ) ≤ (t:ℝ)*(W:ℝ) := by exact_mod_cast hCover
  calc
    _ ≤ (c:ℝ)*(C*F*((g:ℝ)*(n:ℝ)*Z)) := mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg c)
    _ = C*F*(((c:ℝ)*(g:ℝ))*(n:ℝ)*Z) := by ring
    _ ≤ C*F*(((t:ℝ)*(W:ℝ))*(n:ℝ)*Z) := by gcongr
    _ = _ := by ring

theorem block_weights (L : Layout) (g : ℕ) (hg : 0<g) (hCap : g ≤ channelCap L) :
    (blockCount L.alpha g+1)*g ≤ 3*width L ∧ blockCount L.beta g*g ≤ width L := by
  have hAlpha:=blockCount_width_lt L.alpha g hg
  have hBeta:=blockCount_width_lt L.beta g hg
  have ha : L.alpha ≤ channelCap L := Nat.le_max_right _ _
  have hw : width L=channelCap L+L.beta := rfl
  have hFirst : (blockCount L.alpha g+1)*g ≤ L.alpha+2*g := by nlinarith only [hAlpha]
  constructor <;> omega

theorem overhead_bound (L : Layout) (omega : ℝ) (g H : ℕ) (hn : 0<L.halfPrecision)
    (hMass : g*H ≤ L.halfPrecision) :
    ((4000*g*H*(L.alpha+L.beta+1)+1000:ℕ):ℝ) ≤ 9000*envelope L omega := by
  have ha : L.alpha ≤ channelCap L := Nat.le_max_right _ _
  have hG : 1 ≤ channelCap L := Nat.le_max_left _ _
  have hw : width L=channelCap L+L.beta := rfl
  have hWidth : L.alpha+L.beta+1 ≤ 2*width L := by omega
  have hRaw : 4000*g*H*(L.alpha+L.beta+1)+1000 ≤ 8000*L.halfPrecision*width L+1000 := by
    apply Nat.add_le_add_right
    calc
      _ = 4000*(g*H)*(L.alpha+L.beta+1) := by ring
      _ ≤ 4000*L.halfPrecision*(2*width L) := by gcongr
      _ = _ := by ring
  have hRaw' : ((4000*g*H*(L.alpha+L.beta+1)+1000:ℕ):ℝ) ≤
      8000*(L.halfPrecision:ℝ)*(width L:ℝ)+1000 := by exact_mod_cast hRaw
  obtain ⟨he,h1⟩:=envelope_ge L omega hn
  nlinarith only [hRaw',he,h1]

end NLABatchedCoreStoppedRateEnvelope
