module

public import SpectralRegularisation.Implementation.FastL1SweepParamsWork

@[expose] public section

/-! Actual query load and complete logarithmic prefix query inside the
fixed sweep. The queried original-label set is identified with the
signed-coordinate candidate quadrant from generated source history. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepQueryMinimum
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TreeNodes NLAFastL1TreeMeaning
  NLAFastL1GeneratedPointMath NLAFastL1SweepCandidates NLAFastL1SweepPrefixMath NLAFastL1SweepSourceModel
  NLAFastL1SweepProgram NLAFastL1SweepLoad NLAFastL1SweepLoadMeaning NLAFastL1SweepData NLAFastL1SweepParams
  NLAFastL1MinimumAccumulatorCorrect

theorem query_minimum (n xBase outBase treeBase D source i k : ℕ) (original : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ) (baseline : ℕ → ℝ) (s : MachineState)
    (hModel : Model n source original sx sy xs ys xLabels yLabels) (hp : s.pc=84)
    (h : Inner n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k s)
    (hSize : n ≤ 2^D) (hComplete : inserted xLabels k=keyPrefix xs xLabels (key (xs.getD i defaultRecord))) :
    ∃ ticks final,execute sweepProgram ticks s=some final ∧
      sweepProgram[final.pc]?=some (.branchLT 23 12 151 175) ∧
      Inner n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k final ∧
      MinimumAt final 12 13 (score original source sx sy) (candidates n source original sx sy (xLabels i)) ∧
      final.registers 7=(xLabels i:ℝ) ∧ final.memory=s.memory ∧ ticks ≤ 41*D+48 := by
  let f:=score original source sx sy
  let d:=queryPoint s
  have hLoad:=query_load_execute s hp h.shared.params.one
  have hDP:=params_execute h.shared.params hLoad
  have hValidX : i<xs.length:=by rw [hModel.x_length];exact h.query_valid
  obtain ⟨hPointLabel,hPointKey,hPointScore⟩:=query_point_values s xBase i xs defaultRecord hValidX h.shared.read_x h.shared.query_pointer
  have hLabel : d.registers 7=(xLabels i:ℝ):=hPointLabel.trans (hModel.x_scene.label_word i hValidX)
  have hKey : d.registers 14= -payload (xs.getD i defaultRecord):=by
    rw [hPointKey,h.shared.params.real_zero,zero_sub]
  have hFull : Full D ys.length treeBase yLabels f (inserted xLabels k) d.memory:=by
    rw [hModel.y_length]
    exact h.shared.tree
  obtain ⟨tp,e,hRun,hFetch,hMin,hMemory,hIN,hRN,hSeven,hFourteen,ht⟩:=
    NLAFastL1TreeOperationCaller.prefix_in_caller (sweepHeader++insertCode++insertReturn++queryLoad)
      (decodeHeader++decoderCode++finishCode) (.branchLT 23 12 151 175) D treeBase (xLabels i)
      (-payload (xs.getD i defaultRecord)) ys yLabels f (inserted xLabels k) d
      (by simp [d,queryPoint,header_length,insertCode_length,insertReturn_length,queryLoad_length])
      hDP.inputs.query_base hDP.inputs.query_limit hLabel hKey hModel.y_scene.order h.shared.boundaries hFull
  rw [←prefix_embed] at hRun hFetch
  have hAll : execute sweepProgram (5+tp) s=some e:=by
    rw [execute_add,hLoad,Option.bind_some]
    exact hRun
  have hMem : e.memory=s.memory:=hMemory
  have hSet:=query_set n source D i original sx sy xs ys xLabels yLabels hModel hValidX (by rw [hModel.y_length];exact hSize)
  have hCandidateMin : MinimumAt e 12 13 f (candidates n source original sx sy (xLabels i)):=by
    rw [hComplete,hSet] at hMin
    exact hMin
  have hCounter (r : ℕ) (hr : r=114703 ∨ r=114704 ∨ r=114705 ∨ r=114706) : e.indices r=s.indices r:=by
    have hD : d.indices r=s.indices r:=by rcases hr with rfl|rfl|rfl|rfl <;> simp [d,queryPoint]
    have hHigh : 114615 ≤ r:=by rcases hr with rfl|rfl|rfl|rfl <;> omega
    exact (hIN r (by omega)).trans hD
  have hShared : Shared n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k e:={
    params:=params_execute h.shared.params hAll
    query_position:=(hCounter 114703 (Or.inl rfl)).trans h.shared.query_position
    insert_position:=(hCounter 114704 (Or.inr (Or.inl rfl))).trans h.shared.insert_position
    query_pointer:=(hCounter 114705 (Or.inr (Or.inr (Or.inl rfl)))).trans h.shared.query_pointer
    insert_pointer:=(hCounter 114706 (Or.inr (Or.inr (Or.inr rfl)))).trans h.shared.insert_pointer
    query_bound:=h.shared.query_bound
    insert_bound:=h.shared.insert_bound
    read_x:=by rw [hMem];exact h.shared.read_x
    boundaries:=by rw [hMem];exact h.shared.boundaries
    tree:=by rw [hMem];exact h.shared.tree
    outputs:=by rw [hMem];exact h.shared.outputs}
  have hThreshold : e.registers 18=key (xs.getD i defaultRecord):=
    (hRN 18 (by omega)).trans (by simpa [d,queryPoint] using h.threshold)
  have hScore : e.registers 19=f (xLabels i):= (hRN 19 (by omega)).trans (hPointScore.trans h.query_score)
  exact ⟨5+tp,e,hAll,hFetch,⟨hShared,h.query_valid,hThreshold,hScore,h.included⟩,hCandidateMin,
    hSeven.trans hLabel,hMem,by omega⟩

end NLAFastL1SweepQueryMinimum
end
