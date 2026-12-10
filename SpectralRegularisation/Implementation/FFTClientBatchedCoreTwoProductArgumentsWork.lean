module

/- Attributed source port of BatchedCoreTwoProductArgumentsWork; original pinned source SHA256 a508d4a312fc0300c4ccb46e471a278ffff68247bf19568bc8f76a31e2bdd914. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductBuffersWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreTwoProductArguments
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductProgram NLAFFTClientBatchedCoreTwoProductData
open NLAFFTClientBatchedCoreTwoProductCache NLAFFTClientBatchedCoreTwoProductBuffers

theorem ready_transfer (L : Layout) (s t : MachineState) (h : Ready L s)
    (hi : ∀ i, 18000 ≤ i → t.indices i=s.indices i) : Ready L t := by
  refine ⟨?_,?_,choice_transfer L s t h.2.2 hi⟩
  · apply base_transfer L s t h.1
    intro i hs
    exact hi i (by dsimp only [baseSlot] at hs;omega)
  · apply buffers_transfer L s t h.2.1
    intro i hs
    exact hi i (by simp [bufferSlot] at hs;omega)

theorem ready_run (L : Layout) (args : List Assignment) (s : MachineState) (h : Ready L s)
    (hLow : ∀ a∈args, destination a<18000) : Ready L (run args s) := by
  apply ready_transfer L s _ h
  intro i hi
  apply run_index_outside
  intro a ha
  have hw:=hLow a ha
  omega

theorem weight_ready (L : Layout) (s : MachineState) (h : Ready L s) :
    NLABatchedPolynomialWindowData.Inputs (weightLayout L) (run weightAssignments s) := by
  rcases h with ⟨hc,hb,hd⟩
  constructor <;> simp [weightAssignments,run,applyAssignment,destination,value,weightLayout,twicePrecision,triplePrecision,
    hc.order_eq,hc.alpha_eq,hc.beta_eq,hc.channels_eq,hc.precision_eq,hc.weightCount_eq,hc.outputCount_eq,hc.shift_eq,hc.mode_eq,hc.weights_eq,hc.left_eq,hc.right_eq,hc.output_eq,hc.buffer_eq,hc.arena_eq,hc.twice_eq,hc.triple_eq,hc.weightSpan_eq,hc.leftCells_eq,hc.rightCells_eq,hc.leftStride_eq,hc.leftSpan_eq,hc.rightSpan_eq,hc.zero_eq,hc.one_eq,hc.two_eq,hc.three_eq,hb.chunks_eq,hb.weight_eq,hb.left_eq,hb.right_eq,hb.first_eq,hb.second_eq,hb.end_eq,hd.rightCount_eq,hd.firstRows_eq,hd.firstInner_eq,hd.firstCols_eq,hd.firstKeep_eq,hd.secondCount_eq,hd.secondKeep_eq,hd.firstLeft_eq,hd.firstRight_eq,hd.secondLeft_eq,hd.secondRight_eq,hd.secondInner_eq]

theorem left_ready (L : Layout) (s : MachineState) (h : Ready L s) :
    NLABatchedPolynomialWindowData.Inputs (leftLayout L) (run leftAssignments s) := by
  rcases h with ⟨hc,hb,hd⟩
  constructor <;> simp [leftAssignments,run,applyAssignment,destination,value,leftLayout,twicePrecision,triplePrecision,
    hc.order_eq,hc.alpha_eq,hc.beta_eq,hc.channels_eq,hc.precision_eq,hc.weightCount_eq,hc.outputCount_eq,hc.shift_eq,hc.mode_eq,hc.weights_eq,hc.left_eq,hc.right_eq,hc.output_eq,hc.buffer_eq,hc.arena_eq,hc.twice_eq,hc.triple_eq,hc.weightSpan_eq,hc.leftCells_eq,hc.rightCells_eq,hc.leftStride_eq,hc.leftSpan_eq,hc.rightSpan_eq,hc.zero_eq,hc.one_eq,hc.two_eq,hc.three_eq,hb.chunks_eq,hb.weight_eq,hb.left_eq,hb.right_eq,hb.first_eq,hb.second_eq,hb.end_eq,hd.rightCount_eq,hd.firstRows_eq,hd.firstInner_eq,hd.firstCols_eq,hd.firstKeep_eq,hd.secondCount_eq,hd.secondKeep_eq,hd.firstLeft_eq,hd.firstRight_eq,hd.secondLeft_eq,hd.secondRight_eq,hd.secondInner_eq]

theorem right_ready (L : Layout) (s : MachineState) (h : Ready L s) :
    NLABatchedPolynomialWindowData.Inputs (rightLayout L) (run rightAssignments s) := by
  rcases h with ⟨hc,hb,hd⟩
  constructor <;> simp [rightAssignments,run,applyAssignment,destination,value,rightLayout,twicePrecision,triplePrecision,
    hc.order_eq,hc.alpha_eq,hc.beta_eq,hc.channels_eq,hc.precision_eq,hc.weightCount_eq,hc.outputCount_eq,hc.shift_eq,hc.mode_eq,hc.weights_eq,hc.left_eq,hc.right_eq,hc.output_eq,hc.buffer_eq,hc.arena_eq,hc.twice_eq,hc.triple_eq,hc.weightSpan_eq,hc.leftCells_eq,hc.rightCells_eq,hc.leftStride_eq,hc.leftSpan_eq,hc.rightSpan_eq,hc.zero_eq,hc.one_eq,hc.two_eq,hc.three_eq,hb.chunks_eq,hb.weight_eq,hb.left_eq,hb.right_eq,hb.first_eq,hb.second_eq,hb.end_eq,hd.rightCount_eq,hd.firstRows_eq,hd.firstInner_eq,hd.firstCols_eq,hd.firstKeep_eq,hd.secondCount_eq,hd.secondKeep_eq,hd.firstLeft_eq,hd.firstRight_eq,hd.secondLeft_eq,hd.secondRight_eq,hd.secondInner_eq]

theorem first_ready (L : Layout) (s : MachineState) (h : Ready L s) :
    NLAFFTClientPolynomialTallSkinnyData.Inputs (firstLayout L) (run firstAssignments s) := by
  rcases h with ⟨hc,hb,hd⟩
  constructor <;> simp [firstAssignments,run,applyAssignment,destination,value,firstLayout,twicePrecision,triplePrecision,
    hc.order_eq,hc.alpha_eq,hc.beta_eq,hc.channels_eq,hc.precision_eq,hc.weightCount_eq,hc.outputCount_eq,hc.shift_eq,hc.mode_eq,hc.weights_eq,hc.left_eq,hc.right_eq,hc.output_eq,hc.buffer_eq,hc.arena_eq,hc.twice_eq,hc.triple_eq,hc.weightSpan_eq,hc.leftCells_eq,hc.rightCells_eq,hc.leftStride_eq,hc.leftSpan_eq,hc.rightSpan_eq,hc.zero_eq,hc.one_eq,hc.two_eq,hc.three_eq,hb.chunks_eq,hb.weight_eq,hb.left_eq,hb.right_eq,hb.first_eq,hb.second_eq,hb.end_eq,hd.rightCount_eq,hd.firstRows_eq,hd.firstInner_eq,hd.firstCols_eq,hd.firstKeep_eq,hd.secondCount_eq,hd.secondKeep_eq,hd.firstLeft_eq,hd.firstRight_eq,hd.secondLeft_eq,hd.secondRight_eq,hd.secondInner_eq]

theorem second_ready (L : Layout) (s : MachineState) (h : Ready L s) :
    NLAFFTClientPolynomialTallSkinnyData.Inputs (secondLayout L) (run secondAssignments s) := by
  rcases h with ⟨hc,hb,hd⟩
  constructor <;> simp [secondAssignments,run,applyAssignment,destination,value,secondLayout,twicePrecision,triplePrecision,
    hc.order_eq,hc.alpha_eq,hc.beta_eq,hc.channels_eq,hc.precision_eq,hc.weightCount_eq,hc.outputCount_eq,hc.shift_eq,hc.mode_eq,hc.weights_eq,hc.left_eq,hc.right_eq,hc.output_eq,hc.buffer_eq,hc.arena_eq,hc.twice_eq,hc.triple_eq,hc.weightSpan_eq,hc.leftCells_eq,hc.rightCells_eq,hc.leftStride_eq,hc.leftSpan_eq,hc.rightSpan_eq,hc.zero_eq,hc.one_eq,hc.two_eq,hc.three_eq,hb.chunks_eq,hb.weight_eq,hb.left_eq,hb.right_eq,hb.first_eq,hb.second_eq,hb.end_eq,hd.rightCount_eq,hd.firstRows_eq,hd.firstInner_eq,hd.firstCols_eq,hd.firstKeep_eq,hd.secondCount_eq,hd.secondKeep_eq,hd.firstLeft_eq,hd.firstRight_eq,hd.secondLeft_eq,hd.secondRight_eq,hd.secondInner_eq]

theorem join_ready (L : Layout) (s : MachineState) (h : Ready L s) :
    NLABatchedPolynomialJoinData.Inputs (joinLayout L) (run joinAssignments s) := by
  rcases h with ⟨hc,hb,hd⟩
  constructor <;> simp [joinAssignments,run,applyAssignment,destination,value,joinLayout,twicePrecision,triplePrecision,
    hc.order_eq,hc.alpha_eq,hc.beta_eq,hc.channels_eq,hc.precision_eq,hc.weightCount_eq,hc.outputCount_eq,hc.shift_eq,hc.mode_eq,hc.weights_eq,hc.left_eq,hc.right_eq,hc.output_eq,hc.buffer_eq,hc.arena_eq,hc.twice_eq,hc.triple_eq,hc.weightSpan_eq,hc.leftCells_eq,hc.rightCells_eq,hc.leftStride_eq,hc.leftSpan_eq,hc.rightSpan_eq,hc.zero_eq,hc.one_eq,hc.two_eq,hc.three_eq,hb.chunks_eq,hb.weight_eq,hb.left_eq,hb.right_eq,hb.first_eq,hb.second_eq,hb.end_eq,hd.rightCount_eq,hd.firstRows_eq,hd.firstInner_eq,hd.firstCols_eq,hd.firstKeep_eq,hd.secondCount_eq,hd.secondKeep_eq,hd.firstLeft_eq,hd.firstRight_eq,hd.secondLeft_eq,hd.secondRight_eq,hd.secondInner_eq]

end NLAFFTClientBatchedCoreTwoProductArguments
