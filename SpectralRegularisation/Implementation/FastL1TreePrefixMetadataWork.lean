module

public import SpectralRegularisation.Implementation.FastL1TreePrefixConstantWork
public import SpectralRegularisation.Implementation.FastL1TreeLabelSetWork
public import SpectralRegularisation.Implementation.FastL1TreePrefixMathWork

@[expose] public section

/-! Immutable stored query parameters and exact set algebra. All dynamic
tree meanings used by the caller are proof history of executed code. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreePrefixMetadata
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TreeShape
  NLAFastL1TreeLabelSet NLAFastL1TreePrefixMath NLAFastL1TreePrefixProgram

structure Params (D treeBase q : ℕ) (qKey : ℝ) (s : MachineState) : Prop where
  base : s.indices 114600=treeBase
  limit : s.indices 114601=2^D-1
  zero : s.indices 114610=0
  one : s.indices 114611=1
  two : s.indices 114612=2
  nine : s.indices 114613=9
  point_label : s.registers 7=(q:ℝ)
  point_key : s.registers 14=qKey

theorem params_pc {D treeBase q : ℕ} {qKey : ℝ} {s : MachineState}
    (h : Params D treeBase q qKey s) (pc : ℕ) : Params D treeBase q qKey {s with pc:=pc}:={h with}

theorem params_execute {D treeBase q : ℕ} {qKey : ℝ} {s final : MachineState} {ticks : ℕ}
    (h : Params D treeBase q qKey s) (he : execute prefixProgram ticks s=some final) :
    Params D treeBase q qKey final := by
  obtain ⟨hI,hR,hLabel,hKey⟩:=NLAFastL1TreePrefixAudit.execution_frames s final ticks he
  exact {
    base:=(hI 114600 (by omega)).trans h.base
    limit:=(hI 114601 (by omega)).trans h.limit
    zero:=NLAFastL1TreePrefixConstant.execute_value prefixProgram 114610 0 ticks s final NLAFastL1TreePrefixConstant.fixed_zero h.zero he
    one:=NLAFastL1TreePrefixConstant.execute_value prefixProgram 114611 1 ticks s final NLAFastL1TreePrefixConstant.fixed_one h.one he
    two:=NLAFastL1TreePrefixConstant.execute_value prefixProgram 114612 2 ticks s final NLAFastL1TreePrefixConstant.fixed_two h.two he
    nine:=NLAFastL1TreePrefixConstant.execute_value prefixProgram 114613 9 ticks s final NLAFastL1TreePrefixConstant.fixed_nine h.nine he
    point_label:=hLabel.trans h.point_label
    point_key:=hKey.trans h.point_key}

def activePrefix (xs : List Record) (row h : ℕ) (labels : ℕ → ℕ)
    (active : Finset ℕ) (q : ℕ) (qKey : ℝ) : Finset ℕ:=
  (active∩prefixLabels xs row h labels qKey).erase q

def activeNode (n row h : ℕ) (labels : ℕ → ℕ) (active : Finset ℕ) (q : ℕ) : Finset ℕ:=
  (active∩nodeLabels n row h labels).erase q

theorem active_partition (xs : List Record) (row h : ℕ) (labels : ℕ → ℕ)
    (active : Finset ℕ) (q : ℕ) (qKey : ℝ) :
    activePrefix xs row (h+1) labels active q qKey=
      activePrefix xs (2*row) h labels active q qKey ∪
      activePrefix xs (2*row+1) h labels active q qKey := by
  unfold activePrefix
  rw [labels_partition]
  ext k
  simp only [Finset.mem_erase,Finset.mem_inter,Finset.mem_union]
  tauto

theorem active_empty (xs : List Record) (row h : ℕ) (labels : ℕ → ℕ)
    (active : Finset ℕ) (q : ℕ) (qKey : ℝ) (hRanks : prefixRanks xs row h qKey=∅) :
    activePrefix xs row h labels active q qKey=∅ := by simp [activePrefix,prefixLabels,hRanks]

theorem active_full (xs : List Record) (row h : ℕ) (labels : ℕ → ℕ)
    (active : Finset ℕ) (q : ℕ) (qKey : ℝ)
    (hRanks : prefixRanks xs row h qKey=leaves xs.length row h) :
    activePrefix xs row h labels active q qKey=activeNode xs.length row h labels active q := by
  simp only [activePrefix,prefixLabels,hRanks,activeNode,nodeLabels]

end NLAFastL1TreePrefixMetadata
end
