module

public import SpectralRegularisation.Implementation.StructuredInverseDFSRawFramesWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSRetainedWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSRawFrameClients
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot NLAStructuredInverseSchurProgram
  NLAStructuredInverseSchurModel NLAStructuredInverseDFSLayout NLAStructuredInverseDFSPreparedNode
  NLAStructuredInverseDFSRawFrames NLAStructuredInverseDFSRetained
open scoped ComplexOrder

theorem RawFrame.nodes (d : Data) (before after : ℕ → ℝ) (h : RawFrame d before after) :
    leftValues d after=leftValues d before ∧ rightValues d after=rightValues d before :=
  ⟨node_interval_values d.n d.leftNodes before after (h (d.leftNodes,2*d.n) (by simp [rawSpans])),
    node_interval_values d.n d.rightNodes before after (h (d.rightNodes,2*d.n) (by simp [rawSpans]))⟩

theorem RawFrame.positive_block (d : Data) (before after : ℕ → ℝ) (M : CMatrix d.n)
    (h : RawFrame d before after)
    (hPositive : (fromBlocks M (readRect before d.b d.n d.n) (readRect before d.c d.n d.n)
      (readRect before d.lowerRight d.n d.n)).PosDef) :
    (fromBlocks M (readRect after d.b d.n d.n) (readRect after d.c d.n d.n)
      (readRect after d.lowerRight d.n d.n)).PosDef := by
  have hB := readRect_interval_frame before after d.b d.b d.n d.n (d.b+2*d.n*d.n)
    le_rfl le_rfl (h (d.b,2*d.n*d.n) (by simp [rawSpans]))
  have hC := readRect_interval_frame before after d.c d.c d.n d.n (d.c+2*d.n*d.n)
    le_rfl le_rfl (h (d.c,2*d.n*d.n) (by simp [rawSpans]))
  have hD := readRect_interval_frame before after d.lowerRight d.lowerRight d.n d.n (d.lowerRight+2*d.n*d.n)
    le_rfl le_rfl (h (d.lowerRight,2*d.n*d.n) (by simp [rawSpans]))
  rw [hB,hC,hD]
  exact hPositive

theorem RawFrame.trans (d : Data) (before middle after : ℕ → ℝ)
    (h1 : RawFrame d before middle) (h2 : RawFrame d middle after) : RawFrame d before after := by
  intro span hs x hlo hhi
  exact (h2 span hs x hlo hhi).trans (h1 span hs x hlo hhi)

theorem RawFrame.from_interval (d : Data) (before after : ℕ → ℝ) (base stop : ℕ)
    (hBounds : ∀ span ∈ rawSpans d, base ≤ span.1 ∧ span.1+span.2 ≤ stop)
    (hMemory : ∀ x, base ≤ x → x < stop → after x=before x) : RawFrame d before after := by
  intro span hs x hlo hhi
  have hB := hBounds span hs
  exact hMemory x (hB.1.trans hlo) (hhi.trans_le hB.2)

theorem RetainedFrame.from_interval (d : Data) (before after : ℕ → ℝ) (base stop : ℕ)
    (hBounds : ∀ span ∈ retainedSpans d, base ≤ span.1 ∧ span.1+span.2 ≤ stop)
    (hMemory : ∀ x, base ≤ x → x < stop → after x=before x) : RetainedFrame d before after := by
  intro span hs x hlo hhi
  have hB := hBounds span hs
  exact hMemory x (hB.1.trans hlo) (hhi.trans_le hB.2)

theorem first_retained_bounds (N n w base : ℕ) (hSize : N=n+n) :
    ∀ span ∈ retainedSpans (firstData N n w base), base ≤ span.1 ∧ span.1+span.2 ≤ secondInverse N n w base := by
  subst N
  intro span hSpan
  simp only [retainedSpans,inputSpans,rawSpans,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hSpan
  rcases hSpan with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  all_goals dsimp only [firstData,firstBase,rightV,leftV,NLAStructuredInverseDFSLayout.lowerRight,
    lower,upper,principal,inputEnd,inputNodes,inputV,inputU,secondInverse,
    liveEnd,schurBase,correction,lowerSolve,upperSolve,schurV,schurU,rightFactor,leftFactor,thinWords,squareWords]
  all_goals constructor <;> nlinarith

end NLAStructuredInverseDFSRawFrameClients
