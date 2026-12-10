module

/- Attributed source port of BatchedCoreStoppedSlotReadWork; original pinned source SHA256 1ca421dc399da5898ea5459893493c385b63ca4208e77badf4a4a287d44f3343. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedRootStorageWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedStageCapacityWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedSlotRead
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedData NLAFFTClientBatchedCoreStoppedRootStorage
open NLABatchedCoreTwoProductWindowReference NLAFFTClientBatchedCoreStoppedStageCapacity

def SourcePositions (L : Layout) (level vs ws : ℕ) : Prop :=
  (level=0 ∧ vs=L.left ∧ ws=L.right) ∨
    (0<level ∧ vs=slotLeft L level ∧ ws=slotRight L level)

theorem slot_advance (L : Layout) (level : ℕ) :
    slotLeft L (level+1)=slotLeft L level+slotWords L := by dsimp only [slotLeft];ring

theorem slot_pair_end (L : Layout) (level : ℕ) :
    slotRight L level+2*(L.beta*L.halfPrecision)=slotLeft L (level+1) := by
  dsimp only [slotRight,leftWords,slotLeft,slotWords]
  ring

theorem slot_room (L : Layout) (ha : 2≤L.alpha) : 4*L.halfPrecision≤slotWords L := by
  have hm:=Nat.mul_le_mul_right (2*L.halfPrecision) (show 2≤L.alpha+L.beta by omega)
  dsimp only [slotWords]
  nlinarith only [hm]

theorem slot_reads (L : Layout) (level g h shift : ℕ) (hg : 0<g) (ha : 2≤L.alpha)
    (hm : g*(2*h)=L.halfPrecision) (hl : level+2≤L.halfPrecision+2) :
    sourceReadEnd (leftLayout (lowerLayout L g h shift (slotLeft L level) (slotRight L level)))≤commonBuffer L ∧
      sourceReadEnd (rightLayout (lowerLayout L g h shift (slotLeft L level) (slotRight L level)))≤commonBuffer L := by
  have hN : 2*h≤L.halfPrecision := by
    have h:=Nat.mul_le_mul_right (2*h) (show 1≤g by omega)
    nlinarith only [h,hm]
  have hPair:=slot_pair_end L level
  have hRight : slotRight L level≤slotLeft L (level+1) := by omega
  have hRoom:=slot_room L ha
  have hAdvance : slotLeft L (level+2)=slotLeft L (level+1)+slotWords L := by
    simpa only [Nat.add_assoc] using slot_advance L (level+1)
  have hEnd : slotLeft L (level+2)≤commonBuffer L := slotLeft_mono L _ _ hl
  have hLeftRead : sourceReadEnd (leftLayout
      (lowerLayout L g h shift (slotLeft L level) (slotRight L level)))=
      slotRight L level+2*L.halfPrecision+2*h := by
    change slotLeft L level+2*(L.alpha*(g*(2*h))+g*(2*h)+h)=_
    rw [hm]
    dsimp only [slotRight,leftWords]
    ring
  have hRightRead : sourceReadEnd (rightLayout
      (lowerLayout L g h shift (slotLeft L level) (slotRight L level)))=
      slotLeft L (level+1)+2*L.halfPrecision+2*h := by
    change slotRight L level+2*(g*(2*h)+L.beta*(g*(2*h))+h)=_
    rw [hm,←hPair]
    ring
  constructor
  · rw [hLeftRead]
    omega
  · rw [hRightRead]
    omega

theorem lower_reads_from_root (L : Layout) (v : RootStorage L) (level g h shift vs ws : ℕ)
    (hg : 0<g) (hh : 0<h) (hm : g*(2*h)=L.halfPrecision) (hRun : 2*g+1≤L.alpha)
    (hl : level+2≤L.halfPrecision+2) (hs : SourcePositions L level vs ws) :
    sourceReadEnd (weightLayout (lowerLayout L g h shift vs ws))≤commonBuffer L ∧
      sourceReadEnd (leftLayout (lowerLayout L g h shift vs ws))≤commonBuffer L ∧
      sourceReadEnd (rightLayout (lowerLayout L g h shift vs ws))≤commonBuffer L := by
  have hBounds:=mass_bounds L g (2*h) hg (by omega) hm
  have hHalf : h≤L.halfPrecision := by omega
  refine ⟨(weight_read_before L v g h shift vs ws hh hHalf).trans (buffer_before_common L),?_⟩
  rcases hs with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
  · exact ⟨(initial_left_read_before L v g h shift hg hm).trans (buffer_before_common L),
      (initial_right_read_before L v g h shift hg hm).trans (buffer_before_common L)⟩
  · exact slot_reads L level g h shift hg (by omega) hm hl

theorem lower_valid_from_root (L : Layout) (v : RootStorage L) (level g h shift vs ws : ℕ)
    (hg : 0<g) (hh : 0<h) (hm : g*(2*h)=L.halfPrecision) (hRun : 2*g+1≤L.alpha)
    (hl : level+2≤L.halfPrecision+2) (hs : SourcePositions L level vs ws) :
    NLAFFTClientBatchedCoreSharedLowerExecution.Valid (lowerLayout L g h shift vs ws) := by
  obtain ⟨hC,ha,hb,hN,hmCount,hP⟩:=dimension_bounds L
  have hMass:=mass_bounds L g (2*h) hg (by omega) hm
  obtain ⟨hU,hV,hW⟩:=lower_reads_from_root L v level g h shift vs ws hg hh hm hRun hl hs
  apply lower_valid L g h shift vs ws (dimensionCap L) hC hg hh ha hb
    (hMass.1.trans hN) (by omega) hmCount hRun hU hV hW v.temporary_before_output v.accumulator_before_arena

end NLAFFTClientBatchedCoreStoppedSlotRead
