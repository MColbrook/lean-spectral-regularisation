module

/- Attributed source port of BatchedCoreStoppedSlotInputsWork; original pinned source SHA256 7b48d89f706ee9dd69d4fa72a5590df91e4786c21cdaa715ae26c75417d0393c. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedSlotReadWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedSlotInputs
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedData NLAFFTClientBatchedCoreStoppedRootStorage
open NLAFFTClientBatchedCoreStoppedSlotRead

theorem cross_before_next (L : Layout) (v : RootStorage L) (level g h vs ws : ℕ)
    (hm : g*(2*h)=L.halfPrecision) (hs : SourcePositions L level vs ws) :
    vs+4*h*(L.alpha*g)≤slotLeft L (level+1) ∧ ws+4*h*(L.beta*g)≤slotLeft L (level+1) := by
  rcases hs with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
  · obtain ⟨_,hV,hW⟩:=original_sources_before L v
    have hb : L.buffer≤slotLeft L (level+1) := by dsimp only [slotLeft];omega
    constructor
    · have he : 4*h*(L.alpha*g)=2*(L.alpha*L.halfPrecision) := by
        rw [←hm]
        ring
      rw [he]
      exact hV.trans hb
    · have he : 4*h*(L.beta*g)=2*(L.beta*L.halfPrecision) := by
        rw [←hm]
        ring
      rw [he]
      exact hW.trans hb
  · have hV:=slot_left_end L level g (2*h) hm
    have hW:=slot_right_end L level g (2*h) hm
    constructor
    · have he : slotLeft L level+4*h*(L.alpha*g)=slotRight L level := by nlinarith only [hV]
      have hb : slotRight L level≤slotLeft L (level+1) := by omega
      exact (le_of_eq he).trans hb
    · apply le_of_eq
      nlinarith only [hW]

theorem child_positions (L : Layout) (level : ℕ) :
    SourcePositions L (level+1) (slotLeft L (level+1)) (slotRight L (level+1)) :=
  Or.inr ⟨by omega,rfl,rfl⟩

theorem child_ends_before_common (L : Layout) (level g h : ℕ)
    (hm : g*(2*h)=L.halfPrecision) (hl : level+2≤L.halfPrecision+2) :
    slotLeft L (level+1)+4*h*(L.alpha*g)≤commonBuffer L ∧
      slotRight L (level+1)+4*h*(L.beta*g)≤commonBuffer L := by
  have hn:=next_mass g h L.halfPrecision hm
  have hb:=slot_bounds L (level+1) (2*g) h hn (by omega)
  constructor <;> nlinarith only [hb.1,hb.2]

theorem original_prefix_of_cross_frame (L : Layout) (level g h : ℕ)
    (initial memory : ℕ → ℝ)
    (hf : ∀ z,(z<slotLeft L (level+1) ∨ slotLeft L (level+1)+4*h*(L.alpha*g)≤z) →
      (z<slotRight L (level+1) ∨ slotRight L (level+1)+4*h*(L.beta*g)≤z) → memory z=initial z) :
    ∀ z,z<L.buffer → memory z=initial z := by
  intro z hz
  have hb : L.buffer≤slotLeft L (level+1) := by dsimp only [slotLeft];omega
  have hr : slotLeft L (level+1)≤slotRight L (level+1) := by dsimp only [slotRight];omega
  exact hf z (Or.inl (lt_of_lt_of_le hz hb)) (Or.inl (lt_of_lt_of_le hz (hb.trans hr)))

theorem upper_memory_of_cross_frame (L : Layout) (level g h : ℕ)
    (initial memory : ℕ → ℝ)
    (hm : g*(2*h)=L.halfPrecision) (hl : level+2≤L.halfPrecision+2)
    (hf : ∀ z,(z<slotLeft L (level+1) ∨ slotLeft L (level+1)+4*h*(L.alpha*g)≤z) →
      (z<slotRight L (level+1) ∨ slotRight L (level+1)+4*h*(L.beta*g)≤z) → memory z=initial z) :
    ∀ z,commonBuffer L≤z → memory z=initial z := by
  obtain ⟨hV,hW⟩:=child_ends_before_common L level g h hm hl
  intro z hz
  exact hf z (Or.inr (hV.trans hz)) (Or.inr (hW.trans hz))

end NLAFFTClientBatchedCoreStoppedSlotInputs
