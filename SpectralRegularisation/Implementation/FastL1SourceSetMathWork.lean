module

public import SpectralRegularisation.Implementation.FastL1SceneImageMathWork
public import SpectralRegularisation.Implementation.FastL1GeneratedPointMathWork
public import SpectralRegularisation.Implementation.FastL1SweepPrefixMathWork
public import SpectralRegularisation.Implementation.FastL1TreePrefixMetadataWork

@[expose] public section

/-! Exact original-label set queried by the generated/sorted two-counter
sweep. The final set is the scaled-coordinate quadrant with the queried label
removed, including all coordinate ties. All lookup premises below are
the already proved generation/sort Scene conclusions, not raw inputs. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SourceSetMath
open NLAFastL1Record NLAFastL1TreeNodes NLAFastL1RecordGenerateMath
  NLAFastL1GeneratedPointMath NLAFastL1SceneImageMath NLAFastL1SweepPrefixMath
  NLAFastL1TreeShape NLAFastL1TreePrefixMath NLAFastL1TreePrefixMetadata

theorem x_prefix_original (n source : ℕ) (memory : ℕ → ℝ) (sx sy threshold : ℝ)
    (xs : List Record) (labels : ℕ → ℕ)
    (hRanks : ∀ g,g<xs.length → labels g<n ∧ xs.getD g defaultRecord=makeRecord true memory source sx sy (labels g))
    (hOriginal : ∀ j,j<n → ∃ g,g<xs.length ∧ labels g=j ∧ xs.getD g defaultRecord=makeRecord true memory source sx sy j) :
    keyPrefix xs labels threshold=(Finset.range n).filter (fun j=>-(sx*memory (source+2*j)) ≤ threshold) := by
  ext j
  rw [Finset.mem_filter,Finset.mem_range]
  have hMem:=imageWhere_mem_original n (makeRecord true memory source sx sy) xs labels
    (fun r=>key r ≤ threshold) hRanks hOriginal j
  simpa only [keyPrefix,imageWhere,x_key] using hMem

theorem y_prefix_original (n source D : ℕ) (memory : ℕ → ℝ) (sx sy threshold : ℝ)
    (ys : List Record) (labels : ℕ → ℕ) (hSize : ys.length ≤ 2^D)
    (hRanks : ∀ g,g<ys.length → labels g<n ∧ ys.getD g defaultRecord=makeRecord false memory source sx sy (labels g))
    (hOriginal : ∀ j,j<n → ∃ g,g<ys.length ∧ labels g=j ∧ ys.getD g defaultRecord=makeRecord false memory source sx sy j) :
    prefixLabels ys 0 D labels threshold=(Finset.range n).filter (fun j=>-(sy*memory (source+2*j+1)) ≤ threshold) := by
  have hRoot : prefixLabels ys 0 D labels threshold=imageWhere ys labels (fun r=>key r ≤ threshold):=by
    simp only [prefixLabels,prefixRanks,imageWhere,root_leaves _ _ hSize]
  rw [hRoot]
  ext j
  rw [Finset.mem_filter,Finset.mem_range]
  have hMem:=imageWhere_mem_original n (makeRecord false memory source sx sy) ys labels
    (fun r=>key r ≤ threshold) hRanks hOriginal j
  simpa only [y_key] using hMem

theorem queried_set_original (n source D q : ℕ) (memory : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ) (hSize : ys.length ≤ 2^D)
    (hXRanks : ∀ g,g<xs.length → xLabels g<n ∧ xs.getD g defaultRecord=makeRecord true memory source sx sy (xLabels g))
    (hXOriginal : ∀ j,j<n → ∃ g,g<xs.length ∧ xLabels g=j ∧ xs.getD g defaultRecord=makeRecord true memory source sx sy j)
    (hYRanks : ∀ g,g<ys.length → yLabels g<n ∧ ys.getD g defaultRecord=makeRecord false memory source sx sy (yLabels g))
    (hYOriginal : ∀ j,j<n → ∃ g,g<ys.length ∧ yLabels g=j ∧ ys.getD g defaultRecord=makeRecord false memory source sx sy j) :
    activePrefix ys 0 D yLabels
        (keyPrefix xs xLabels (key (makeRecord true memory source sx sy q))) q
        (key (makeRecord false memory source sx sy q))=
      (Finset.range n).filter (fun j=>j≠q ∧
        sx*memory (source+2*q) ≤ sx*memory (source+2*j) ∧
        sy*memory (source+2*q+1) ≤ sy*memory (source+2*j+1)) := by
  unfold activePrefix
  rw [x_prefix_original n source memory sx sy _ xs xLabels hXRanks hXOriginal,
    y_prefix_original n source D memory sx sy _ ys yLabels hSize hYRanks hYOriginal]
  ext j
  simp only [Finset.mem_erase,Finset.mem_inter,Finset.mem_filter,Finset.mem_range,x_key,y_key,neg_le_neg_iff]
  tauto

end NLAFastL1SourceSetMath
end
