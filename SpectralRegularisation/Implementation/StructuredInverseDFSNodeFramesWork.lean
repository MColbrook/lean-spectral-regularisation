module

public import SpectralRegularisation.Implementation.StructuredInverseDFSPreparedNodeWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSNodeFrames
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSNodeModel NLAStructuredInverseDFSPreparedNode
open scoped ComplexOrder

theorem readRect_high_frame (before after : ℕ → ℝ) (base address rows cols : ℕ)
    (hBase : base≤address) (hHigh : ∀ x, base≤x → after x=before x) :
    readRect after address rows cols=readRect before address rows cols := by
  funext i j
  apply Complex.ext <;> dsimp [readRect]
  all_goals exact hHigh _ (by omega)

theorem NodeInput.high_transfer (N w base : ℕ) (before after : ℕ → ℝ)
    (h : NodeInput N w base before) (hHigh : ∀ x, base≤x → after x=before x) : NodeInput N w base after := by
  have hU : base ≤ inputU N w base := by dsimp [inputU];omega
  have hV : base ≤ inputV N w base := by dsimp [inputV,inputU];omega
  have hNodes : base ≤ inputNodes N w base := by dsimp [inputNodes,inputV,inputU];omega
  have hA := readRect_high_frame before after base base N N le_rfl hHigh
  have hReadU := readRect_high_frame before after base (inputU N w base) N w hU hHigh
  have hReadV := readRect_high_frame before after base (inputV N w base) w N hV hHigh
  have hValues : nodeValues N w base after=nodeValues N w base before := by
    funext i
    apply Complex.ext <;> dsimp [nodeValues,NLANodewiseQuotient.complexWord]
    all_goals exact hHigh _ (by omega)
  constructor
  · rw [hA];exact h.positive
  · rw [hA,hReadU,hReadV,hValues];exact h.displacement
  · rw [hValues];exact h.injective

theorem Gathered.high_transfer (n w base : ℕ) (original before after : ℕ → ℝ)
    (h : Gathered n w base original before) (hHigh : ∀ x, base≤x → after x=before x) :
    Gathered n w base original after := by
  have hBounds : base≤principal (n+n) n w base ∧ base≤upper (n+n) n w base ∧
      base≤lower (n+n) n w base ∧ base≤lowerRight (n+n) n w base ∧
      base≤leftV (n+n) n w base ∧ base≤rightV (n+n) n w base := by
    dsimp only [rightV,leftV,lowerRight,lower,upper,principal,inputEnd,inputNodes,inputV,inputU]
    repeat' apply And.intro
    all_goals omega
  exact ⟨(readRect_high_frame before after base _ n n hBounds.1 hHigh).trans h.principal_eq,
    (readRect_high_frame before after base _ n n hBounds.2.1 hHigh).trans h.upper_eq,
    (readRect_high_frame before after base _ n n hBounds.2.2.1 hHigh).trans h.lower_eq,
    (readRect_high_frame before after base _ n n hBounds.2.2.2.1 hHigh).trans h.lowerRight_eq,
    (readRect_high_frame before after base _ w n hBounds.2.2.2.2.1 hHigh).trans h.leftV_eq,
    (readRect_high_frame before after base _ w n hBounds.2.2.2.2.2 hHigh).trans h.rightV_eq⟩

end NLAStructuredInverseDFSNodeFrames
