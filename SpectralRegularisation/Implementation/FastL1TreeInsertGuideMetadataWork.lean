module

public import SpectralRegularisation.Implementation.FastL1TreeInsertMetadataWork

@[expose] public section

/-! The actually executed guide advances logical depth by one, keeps the
point value/label/key and full static table, and changes no heap word. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeInsertGuideMetadata
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TreeShape NLAFastL1TreeNodes
  NLAFastL1TreeParentLoopData NLAFastL1TreeInsertProgram NLAFastL1TreeInsertGuide
  NLAFastL1TreeInsertRank NLAFastL1TreeInsertMetadata

theorem guide_metadata_correct (D treeBase g d row : ℕ) (xs : List Record)
    (labels : ℕ → ℕ) (f : ℕ → ℝ) (s : MachineState) (hScene : Scene xs labels)
    (hp : s.pc=42) (hMeta : Metadata D treeBase xs labels f g d row s)
    (hd : d<D) (hr : row<2^d) (hg : g∈leaves xs.length row (D-d)) :
    ∃ ticks childRow final,execute insertProgram ticks s=some final ∧ final.pc=5 ∧
      childRow<2^(d+1) ∧ Metadata D treeBase xs labels f g (d+1) childRow final ∧
      g∈leaves xs.length childRow (D-(d+1)) ∧ final.memory=s.memory ∧ ticks ≤ 16 := by
  let h:=D-(d+1)
  have hRemain : D-d=h+1:=by dsimp [h];omega
  have hExponent : D=d+(h+1):=by dsimp [h];omega
  have hG : g<xs.length:=(mem_leaves xs.length row (D-d) g).mp hg |>.1
  have hPointLabel : s.registers 7=label (xs.getD g defaultRecord):=
    hMeta.point_label.trans (hScene.label_word g hG).symm
  have hPoint : g∈leaves xs.length row (h+1):=by rw [←hRemain];exact hg
  have hBms : Boundaries (2^(d+(h+1))) xs treeBase 0 s.memory:=by rw [←hExponent];exact hMeta.boundaries
  obtain ⟨childRow,hRow,hIndex,hMember⟩:=guide_child xs hScene.order d row h g treeBase s hr hPoint
    hMeta.base hMeta.index hMeta.point_key hPointLabel hBms
  obtain ⟨t,he,ht⟩:=guide_execute s hp hMeta.zero hMeta.one hMeta.two hMeta.nine
  rcases guide_parameters s with ⟨hBase,hLimit,hZero,hOne,hTwo,hNine⟩
  rcases guide_points s with ⟨hValue,hLabel,hKey⟩
  have hNew : Metadata D treeBase xs labels f g (d+1) childRow (guideOutput s):={
    base:=hBase.trans hMeta.base
    limit:=hLimit.trans hMeta.limit
    index:=hIndex
    zero:=hZero.trans hMeta.zero
    one:=hOne.trans hMeta.one
    two:=hTwo.trans hMeta.two
    nine:=hNine.trans hMeta.nine
    point_value:=hValue.trans hMeta.point_value
    point_label:=hLabel.trans hMeta.point_label
    point_key:=hKey.trans hMeta.point_key
    boundaries:=by rw [guide_memory];exact hMeta.boundaries}
  exact ⟨t,childRow,guideOutput s,he,guide_pc s,hRow,hNew,hMember,guide_memory s,ht⟩

end NLAFastL1TreeInsertGuideMetadata
end
