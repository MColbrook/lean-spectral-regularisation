module

public import SpectralRegularisation.Implementation.StructuredInverseDFSResultCopyWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSRawFrames
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot
  NLAStructuredInverseSchurProgram NLAStructuredInverseSchurModel
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSPreparedNode

def rawSpans (d : Data) : List (ℕ × ℕ) :=
  [(d.b,2*d.n*d.n),(d.c,2*d.n*d.n),(d.lowerRight,2*d.n*d.n),
    (d.u1,2*d.n*d.w),(d.u2,2*d.n*d.w),(d.v1,2*d.w*d.n),(d.v2,2*d.w*d.n),
    (d.leftNodes,2*d.n),(d.rightNodes,2*d.n)]

def RawFrame (d : Data) (before after : ℕ → ℝ) : Prop :=
  ∀ span ∈ rawSpans d, ∀ x, span.1 ≤ x → x < span.1+span.2 → after x=before x

theorem node_interval_values (n source : ℕ) (before after : ℕ → ℝ)
    (hFrame : ∀ x, source ≤ x → x < source+2*n → after x=before x) :
    (fun i : Fin n => NLANodewiseQuotient.complexWord after (source+2*i.val))=
      (fun i : Fin n => NLANodewiseQuotient.complexWord before (source+2*i.val)) := by
  funext i
  apply Complex.ext <;> dsimp [NLANodewiseQuotient.complexWord]
  all_goals exact hFrame _ (by omega) (by have hi:=i.isLt;omega)

theorem transfer_displacement (d : Data) (before after : ℕ → ℝ) (M : CMatrix d.n)
    (hDisp : OriginalDisplacement d before M) (hFrame : RawFrame d before after) :
    OriginalDisplacement d after M := by
  have hB : readRect after d.b d.n d.n=readRect before d.b d.n d.n :=
    readRect_interval_frame before after d.b d.b d.n d.n (d.b+2*d.n*d.n)
      le_rfl le_rfl (hFrame (d.b,2*d.n*d.n) (by simp [rawSpans]))
  have hC : readRect after d.c d.n d.n=readRect before d.c d.n d.n :=
    readRect_interval_frame before after d.c d.c d.n d.n (d.c+2*d.n*d.n)
      le_rfl le_rfl (hFrame (d.c,2*d.n*d.n) (by simp [rawSpans]))
  have hD : readRect after d.lowerRight d.n d.n=readRect before d.lowerRight d.n d.n :=
    readRect_interval_frame before after d.lowerRight d.lowerRight d.n d.n (d.lowerRight+2*d.n*d.n)
      le_rfl le_rfl (hFrame (d.lowerRight,2*d.n*d.n) (by simp [rawSpans]))
  have hU1 : readRect after d.u1 d.n d.w=readRect before d.u1 d.n d.w :=
    readRect_interval_frame before after d.u1 d.u1 d.n d.w (d.u1+2*d.n*d.w)
      le_rfl le_rfl (hFrame (d.u1,2*d.n*d.w) (by simp [rawSpans]))
  have hU2 : readRect after d.u2 d.n d.w=readRect before d.u2 d.n d.w :=
    readRect_interval_frame before after d.u2 d.u2 d.n d.w (d.u2+2*d.n*d.w)
      le_rfl le_rfl (hFrame (d.u2,2*d.n*d.w) (by simp [rawSpans]))
  have hV1 : readRect after d.v1 d.w d.n=readRect before d.v1 d.w d.n :=
    readRect_interval_frame before after d.v1 d.v1 d.w d.n (d.v1+2*d.w*d.n)
      le_rfl le_rfl (hFrame (d.v1,2*d.w*d.n) (by simp [rawSpans]))
  have hV2 : readRect after d.v2 d.w d.n=readRect before d.v2 d.w d.n :=
    readRect_interval_frame before after d.v2 d.v2 d.w d.n (d.v2+2*d.w*d.n)
      le_rfl le_rfl (hFrame (d.v2,2*d.w*d.n) (by simp [rawSpans]))
  have hL : leftValues d after=leftValues d before :=
    node_interval_values d.n d.leftNodes before after (hFrame (d.leftNodes,2*d.n) (by simp [rawSpans]))
  have hR : rightValues d after=rightValues d before :=
    node_interval_values d.n d.rightNodes before after (hFrame (d.rightNodes,2*d.n) (by simp [rawSpans]))
  unfold OriginalDisplacement
  rw [hL,hR,hB,hC,hD,hU1,hU2,hV1,hV2]
  exact hDisp

theorem frame_from_write (d : Data) (before after : ℕ → ℝ) (target count : ℕ)
    (hSeparate : ∀ span ∈ rawSpans d, span.1+span.2 ≤ target ∨ target+count ≤ span.1)
    (hMemory : ∀ x, x < target ∨ target+count ≤ x → after x=before x) : RawFrame d before after := by
  intro span hSpan x hlo hhi
  apply hMemory x
  rcases hSeparate span hSpan with hLeft|hRight
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem first_raw_bounds (N n w base : ℕ) (hSize : N=n+n) :
    ∀ span ∈ rawSpans (firstData N n w base), base ≤ span.1 ∧ span.1+span.2 ≤ firstBase N n w base := by
  subst N
  intro span hSpan
  simp only [rawSpans,List.mem_cons,List.not_mem_nil,or_false] at hSpan
  rcases hSpan with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals dsimp only [firstData,firstBase,rightV,leftV,NLAStructuredInverseDFSLayout.lowerRight,
    lower,upper,principal,inputEnd,inputNodes,inputV,inputU]
  all_goals constructor <;> nlinarith

theorem result_copy_separates_raw (N n w base : ℕ) (hSize : N=n+n) (second : Bool) :
    ∀ span ∈ rawSpans (firstData N n w base),
      span.1+span.2 ≤ NLAStructuredInverseDFSResultCopy.target N n w base second ∨
      NLAStructuredInverseDFSResultCopy.target N n w base second+2*n*n ≤ span.1 := by
  subst N
  intro span hSpan
  simp only [rawSpans,List.mem_cons,List.not_mem_nil,or_false] at hSpan
  rcases hSpan with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases second
  all_goals simp [firstData,NLAStructuredInverseDFSResultCopy.target,secondInverse,
    firstBase,rightV,leftV,NLAStructuredInverseDFSLayout.lowerRight,lower,upper,principal,
    inputEnd,inputNodes,inputV,inputU,liveEnd,schurBase,correction,lowerSolve,upperSolve,schurV,schurU,
    rightFactor,leftFactor,thinWords,squareWords]
  all_goals first | exact Or.inl (by nlinarith) | exact Or.inr (by nlinarith)

end NLAStructuredInverseDFSRawFrames
