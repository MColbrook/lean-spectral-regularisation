module

public import SpectralRegularisation.Implementation.StructuredInverseDFSRawFramesWork
public import SpectralRegularisation.Implementation.StructuredInverseAfterChildFirstPhaseWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSRetained
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot NLAStructuredInverseSchurProgram
  NLAStructuredInverseSchurModel NLAStructuredInverseSchurRepresentation
  NLAStructuredInverseDFSRawFrames NLAStructuredInverseDFSPreparedNode

/-- Stored equations depend only on the actual parent arrays. Unlike an entire
prefix-memory equality, they survive stack writes below the active node. -/
structure Retained (d : Data) (memory : ℕ → ℝ) : Prop where
  left_eq : readRect memory (leftFactor d) d.n d.w=LU d memory
  right_eq : readRect memory (rightFactor d) d.w d.n=RV d memory
  u_eq : readRect memory (schurU d) d.n d.w=US d memory
  v_eq : readRect memory (schurV d) d.w d.n=VS d memory
  p_eq : readRect memory (upperSolve d) d.n d.n=P d memory
  q_eq : readRect memory (lowerSolve d) d.n d.n=Q d memory
  s_eq : readRect memory (schurBase d) d.n d.n=S d memory

def inputSpans (d : Data) : List (ℕ × ℕ) := (d.k,2*d.n*d.n)::rawSpans d

def retainedSpans (d : Data) : List (ℕ × ℕ) := inputSpans d++
  [(leftFactor d,2*d.n*d.w),(rightFactor d,2*d.w*d.n),(schurU d,2*d.n*d.w),(schurV d,2*d.w*d.n),
    (upperSolve d,2*d.n*d.n),(lowerSolve d,2*d.n*d.n),(schurBase d,2*d.n*d.n)]

def RetainedFrame (d : Data) (before after : ℕ → ℝ) : Prop :=
  ∀ span ∈ retainedSpans d, ∀ x, span.1 ≤ x → x < span.1+span.2 → after x=before x

theorem inputSpans_bound (d : Data) (hLayout : Layout d) : ∀ span ∈ inputSpans d, span.1+span.2 ≤ d.base := by
  rcases hLayout with ⟨hK,hB,hC,hD,hU1,hU2,hV1,hV2,hL,hR⟩
  dsimp only [squareWords,thinWords] at *
  intro span hSpan
  simp only [inputSpans,rawSpans,List.mem_cons,List.not_mem_nil,or_false] at hSpan
  rcases hSpan with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals dsimp only
  all_goals nlinarith

theorem retained_of_schur (d : Data) (original : ℕ → ℝ) (s : MachineState) (hLayout : Layout d)
    (hLive : LiveValues d original s)
    (hP : readRect s.memory (upperSolve d) d.n d.n=P d original)
    (hQ : readRect s.memory (lowerSolve d) d.n d.n=Q d original)
    (hS : readRect s.memory (schurBase d) d.n d.n=S d original) : Retained d s.memory := by
  have hK : readRect s.memory d.k d.n d.n=readRect original d.k d.n d.n :=
    NLASkinnyDenseSetup.readRect_low_frame original s.memory d.k d.n d.n d.base
      (inputSpans_bound d hLayout (d.k,2*d.n*d.n) (by simp [inputSpans,rawSpans])) hLive.source_memory
  have hB : readRect s.memory d.b d.n d.n=readRect original d.b d.n d.n :=
    NLASkinnyDenseSetup.readRect_low_frame original s.memory d.b d.n d.n d.base
      (inputSpans_bound d hLayout (d.b,2*d.n*d.n) (by simp [inputSpans,rawSpans])) hLive.source_memory
  have hC : readRect s.memory d.c d.n d.n=readRect original d.c d.n d.n :=
    NLASkinnyDenseSetup.readRect_low_frame original s.memory d.c d.n d.n d.base
      (inputSpans_bound d hLayout (d.c,2*d.n*d.n) (by simp [inputSpans,rawSpans])) hLive.source_memory
  have hD : readRect s.memory d.lowerRight d.n d.n=readRect original d.lowerRight d.n d.n :=
    NLASkinnyDenseSetup.readRect_low_frame original s.memory d.lowerRight d.n d.n d.base
      (inputSpans_bound d hLayout (d.lowerRight,2*d.n*d.n) (by simp [inputSpans,rawSpans])) hLive.source_memory
  have hU1 : readRect s.memory d.u1 d.n d.w=readRect original d.u1 d.n d.w :=
    NLASkinnyDenseSetup.readRect_low_frame original s.memory d.u1 d.n d.w d.base
      (inputSpans_bound d hLayout (d.u1,2*d.n*d.w) (by simp [inputSpans,rawSpans])) hLive.source_memory
  have hU2 : readRect s.memory d.u2 d.n d.w=readRect original d.u2 d.n d.w :=
    NLASkinnyDenseSetup.readRect_low_frame original s.memory d.u2 d.n d.w d.base
      (inputSpans_bound d hLayout (d.u2,2*d.n*d.w) (by simp [inputSpans,rawSpans])) hLive.source_memory
  have hV1 : readRect s.memory d.v1 d.w d.n=readRect original d.v1 d.w d.n :=
    NLASkinnyDenseSetup.readRect_low_frame original s.memory d.v1 d.w d.n d.base
      (inputSpans_bound d hLayout (d.v1,2*d.w*d.n) (by simp [inputSpans,rawSpans])) hLive.source_memory
  have hV2 : readRect s.memory d.v2 d.w d.n=readRect original d.v2 d.w d.n :=
    NLASkinnyDenseSetup.readRect_low_frame original s.memory d.v2 d.w d.n d.base
      (inputSpans_bound d hLayout (d.v2,2*d.w*d.n) (by simp [inputSpans,rawSpans])) hLive.source_memory
  constructor
  · simpa only [LU,hK,hU1] using hLive.left_eq
  · simpa only [RV,hV1,hK] using hLive.right_eq
  · simpa only [US,hU2,hC,hK,hU1] using hLive.u_eq
  · simpa only [VS,hV2,hV1,hK,hB] using hLive.v_eq
  · simpa only [P,hK,hB] using hP
  · simpa only [Q,hC,hK] using hQ
  · simpa only [S,Q,hD,hC,hK,hB] using hS

theorem Retained.transfer (d : Data) (before after : ℕ → ℝ)
    (h : Retained d before) (hFrame : RetainedFrame d before after) : Retained d after := by
  have hK : readRect after (d.k) d.n d.n=readRect before (d.k) d.n d.n :=
    readRect_interval_frame before after (d.k) (d.k) d.n d.n ((d.k)+2*d.n*d.n)
      le_rfl le_rfl (hFrame (d.k,2*d.n*d.n) (by simp [retainedSpans,inputSpans,rawSpans]))
  have hB : readRect after (d.b) d.n d.n=readRect before (d.b) d.n d.n :=
    readRect_interval_frame before after (d.b) (d.b) d.n d.n ((d.b)+2*d.n*d.n)
      le_rfl le_rfl (hFrame (d.b,2*d.n*d.n) (by simp [retainedSpans,inputSpans,rawSpans]))
  have hC : readRect after (d.c) d.n d.n=readRect before (d.c) d.n d.n :=
    readRect_interval_frame before after (d.c) (d.c) d.n d.n ((d.c)+2*d.n*d.n)
      le_rfl le_rfl (hFrame (d.c,2*d.n*d.n) (by simp [retainedSpans,inputSpans,rawSpans]))
  have hD : readRect after (d.lowerRight) d.n d.n=readRect before (d.lowerRight) d.n d.n :=
    readRect_interval_frame before after (d.lowerRight) (d.lowerRight) d.n d.n ((d.lowerRight)+2*d.n*d.n)
      le_rfl le_rfl (hFrame (d.lowerRight,2*d.n*d.n) (by simp [retainedSpans,inputSpans,rawSpans]))
  have hU1 : readRect after (d.u1) d.n d.w=readRect before (d.u1) d.n d.w :=
    readRect_interval_frame before after (d.u1) (d.u1) d.n d.w ((d.u1)+2*d.n*d.w)
      le_rfl le_rfl (hFrame (d.u1,2*d.n*d.w) (by simp [retainedSpans,inputSpans,rawSpans]))
  have hU2 : readRect after (d.u2) d.n d.w=readRect before (d.u2) d.n d.w :=
    readRect_interval_frame before after (d.u2) (d.u2) d.n d.w ((d.u2)+2*d.n*d.w)
      le_rfl le_rfl (hFrame (d.u2,2*d.n*d.w) (by simp [retainedSpans,inputSpans,rawSpans]))
  have hV1 : readRect after (d.v1) d.w d.n=readRect before (d.v1) d.w d.n :=
    readRect_interval_frame before after (d.v1) (d.v1) d.w d.n ((d.v1)+2*d.w*d.n)
      le_rfl le_rfl (hFrame (d.v1,2*d.w*d.n) (by simp [retainedSpans,inputSpans,rawSpans]))
  have hV2 : readRect after (d.v2) d.w d.n=readRect before (d.v2) d.w d.n :=
    readRect_interval_frame before after (d.v2) (d.v2) d.w d.n ((d.v2)+2*d.w*d.n)
      le_rfl le_rfl (hFrame (d.v2,2*d.w*d.n) (by simp [retainedSpans,inputSpans,rawSpans]))
  have hLeft : readRect after (leftFactor d) d.n d.w=readRect before (leftFactor d) d.n d.w :=
    readRect_interval_frame before after (leftFactor d) (leftFactor d) d.n d.w ((leftFactor d)+2*d.n*d.w)
      le_rfl le_rfl (hFrame (leftFactor d,2*d.n*d.w) (by simp [retainedSpans,inputSpans,rawSpans]))
  have hRight : readRect after (rightFactor d) d.w d.n=readRect before (rightFactor d) d.w d.n :=
    readRect_interval_frame before after (rightFactor d) (rightFactor d) d.w d.n ((rightFactor d)+2*d.w*d.n)
      le_rfl le_rfl (hFrame (rightFactor d,2*d.w*d.n) (by simp [retainedSpans,inputSpans,rawSpans]))
  have hU : readRect after (schurU d) d.n d.w=readRect before (schurU d) d.n d.w :=
    readRect_interval_frame before after (schurU d) (schurU d) d.n d.w ((schurU d)+2*d.n*d.w)
      le_rfl le_rfl (hFrame (schurU d,2*d.n*d.w) (by simp [retainedSpans,inputSpans,rawSpans]))
  have hV : readRect after (schurV d) d.w d.n=readRect before (schurV d) d.w d.n :=
    readRect_interval_frame before after (schurV d) (schurV d) d.w d.n ((schurV d)+2*d.w*d.n)
      le_rfl le_rfl (hFrame (schurV d,2*d.w*d.n) (by simp [retainedSpans,inputSpans,rawSpans]))
  have hP : readRect after (upperSolve d) d.n d.n=readRect before (upperSolve d) d.n d.n :=
    readRect_interval_frame before after (upperSolve d) (upperSolve d) d.n d.n ((upperSolve d)+2*d.n*d.n)
      le_rfl le_rfl (hFrame (upperSolve d,2*d.n*d.n) (by simp [retainedSpans,inputSpans,rawSpans]))
  have hQ : readRect after (lowerSolve d) d.n d.n=readRect before (lowerSolve d) d.n d.n :=
    readRect_interval_frame before after (lowerSolve d) (lowerSolve d) d.n d.n ((lowerSolve d)+2*d.n*d.n)
      le_rfl le_rfl (hFrame (lowerSolve d,2*d.n*d.n) (by simp [retainedSpans,inputSpans,rawSpans]))
  have hS : readRect after (schurBase d) d.n d.n=readRect before (schurBase d) d.n d.n :=
    readRect_interval_frame before after (schurBase d) (schurBase d) d.n d.n ((schurBase d)+2*d.n*d.n)
      le_rfl le_rfl (hFrame (schurBase d,2*d.n*d.n) (by simp [retainedSpans,inputSpans,rawSpans]))
  constructor
  · simpa only [LU,hLeft,hK,hU1] using h.left_eq
  · simpa only [RV,hRight,hV1,hK] using h.right_eq
  · simpa only [US,hU,hU2,hC,hK,hU1] using h.u_eq
  · simpa only [VS,hV,hV2,hV1,hK,hB] using h.v_eq
  · simpa only [P,hP,hK,hB] using h.p_eq
  · simpa only [Q,hQ,hC,hK] using h.q_eq
  · simpa only [S,Q,hS,hD,hC,hK,hB] using h.s_eq

theorem Retained.live_values (d : Data) (s : MachineState) (h : Retained d s.memory) : LiveValues d s.memory s :=
  ⟨h.left_eq,h.right_eq,h.u_eq,h.v_eq,by intros;rfl⟩

theorem Retained.after_child_algebra (d : Data) (s : MachineState) (h : Retained d s.memory)
    (hLayout : Layout d) (M : CMatrix d.n) (childInverse base output : ℕ)
    (hKM : readRect s.memory d.k d.n d.n*M=1) (hMK : M*readRect s.memory d.k d.n d.n=1)
    (hDisp : OriginalDisplacement d s.memory M)
    (hTS : readRect s.memory childInverse d.n d.n*readRect s.memory (schurBase d) d.n d.n=1)
    (hST : readRect s.memory (schurBase d) d.n d.n*readRect s.memory childInverse d.n d.n=1) :
    NLAStructuredInverseAfterChildModel.AlgebraInputs
      (NLAStructuredInverseAfterChildFirstPhase.fromFirstData d childInverse base output) s.memory :=
  NLAStructuredInverseAfterChildFirstPhase.algebra_from_first_phase d childInverse base output s.memory s
    hLayout M hKM hMK hDisp (Retained.live_values d s h) h.p_eq h.q_eq h.s_eq hTS hST

end NLAStructuredInverseDFSRetained
