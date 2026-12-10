module

public import SpectralRegularisation.Implementation.FastL1RecordGenerateSceneWork
public import SpectralRegularisation.Implementation.FastL1GeneratedPointMathWork

@[expose] public section

/-! Mathematical history of the two actually generated/sorted record
lists. This model is derived below from exact generator/sorter outputs;
it is not a premise of the approved raw nearest-neighbor endpoint. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepSourceModel
open NLAFastL1Record NLAFastL1TreeNodes NLAFastL1TreeInsertMetadata
  NLAFastL1RecordGenerateMath NLAFastL1RecordGenerateScene NLAFastL1GeneratedPointMath

structure Model (n source : ℕ) (original : ℕ → ℝ) (sx sy : ℝ) (xs ys : List Record)
    (xLabels yLabels : ℕ → ℕ) : Prop where
  x_scene : Scene xs xLabels
  y_scene : Scene ys yLabels
  x_length : xs.length=n
  y_length : ys.length=n
  x_rank : ∀ g,g<xs.length → xLabels g<n ∧ xs.getD g defaultRecord=makeRecord true original source sx sy (xLabels g)
  x_original : ∀ j,j<n → ∃ g,g<xs.length ∧ xLabels g=j ∧ xs.getD g defaultRecord=makeRecord true original source sx sy j
  y_rank : ∀ g,g<ys.length → yLabels g<n ∧ ys.getD g defaultRecord=makeRecord false original source sx sy (yLabels g)
  y_original : ∀ j,j<n → ∃ g,g<ys.length ∧ yLabels g=j ∧ ys.getD g defaultRecord=makeRecord false original source sx sy j

theorem generatedModel_exists (n source : ℕ) (original : ℕ → ℝ) (sx sy : ℝ) :
    let xs:=((List.range n).map (makeRecord true original source sx sy)).mergeSort (fun u v=>decide (u ≤ v))
    let ys:=((List.range n).map (makeRecord false original source sx sy)).mergeSort (fun u v=>decide (u ≤ v))
    ∃ xLabels yLabels,Model n source original sx sy xs ys xLabels yLabels := by
  dsimp only
  obtain ⟨xLabels,hXScene,hXLen,hXRanks,hXOriginal⟩:=generated_sorted_scene true n source original sx sy
  obtain ⟨yLabels,hYScene,hYLen,hYRanks,hYOriginal⟩:=generated_sorted_scene false n source original sx sy
  exact ⟨xLabels,yLabels,⟨hXScene,hYScene,hXLen,hYLen,hXRanks,hXOriginal,hYRanks,hYOriginal⟩⟩

theorem x_value (n source : ℕ) (original : ℕ → ℝ) (sx sy : ℝ) (xs ys : List Record)
    (xLabels yLabels : ℕ → ℕ) (h : Model n source original sx sy xs ys xLabels yLabels)
    (i : ℕ) (hi : i<xs.length) :
    payload (xs.getD i defaultRecord)-key (xs.getD i defaultRecord)=score original source sx sy (xLabels i) := by
  rw [(h.x_rank i hi).2]
  exact x_score original source sx sy (xLabels i)

theorem insertion_lookup (n source : ℕ) (original : ℕ → ℝ) (sx sy : ℝ) (xs ys : List Record)
    (xLabels yLabels : ℕ → ℕ) (h : Model n source original sx sy xs ys xLabels yLabels)
    (i : ℕ) (hi : i<xs.length) :
    ∃ g,g<ys.length ∧ yLabels g=xLabels i ∧ key (ys.getD g defaultRecord)=-payload (xs.getD i defaultRecord) := by
  obtain ⟨g,hg,hLabel,hRecord⟩:=h.y_original (xLabels i) (h.x_rank i hi).1
  refine ⟨g,hg,hLabel,?_⟩
  rw [hRecord,(h.x_rank i hi).2]
  exact (x_ykey original source sx sy (xLabels i)).symm

end NLAFastL1SweepSourceModel
end
