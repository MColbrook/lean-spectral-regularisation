module

public import SpectralRegularisation.Implementation.FastL1SweepParamsWork
public import SpectralRegularisation.Implementation.FastL1SweepArenaFrameWork

@[expose] public section

/-! Extend the outer history after the actual current-label word update.
The single-word equality supplies all source/tree/output frame facts;
no sorted prefix, minimum answer or path is assumed at the raw endpoint. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepFinish
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TreeNodes NLAFastL1RecordMemory
  NLAFastL1GeneratedPointMath NLAFastL1SweepCandidates NLAFastL1SweepOutputMath NLAFastL1SweepPrefixMath
  NLAFastL1SweepSourceModel NLAFastL1SweepProgram NLAFastL1SweepData NLAFastL1SweepParams NLAFastL1SweepArenaFrame

theorem finish_outer (n xBase outBase treeBase D source i k : ℕ) (original : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ) (baseline : ℕ → ℝ) (s final : MachineState) (ticks : ℕ) (value : ℝ)
    (hModel : Model n source original sx sy xs ys xLabels yLabels)
    (h : Inner n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k s)
    (he : execute sweepProgram ticks s=some final)
    (hQuery : final.indices 114703=i+1) (hInsert : final.indices 114704=k)
    (hQueryPointer : final.indices 114705=xBase+3*(i+1)) (hInsertPointer : final.indices 114706=xBase+3*k)
    (hMemory : final.memory=Function.update s.memory (outBase+xLabels i) value)
    (hResult : Result (score original source sx sy) baseline (candidates n source original sx sy) (xLabels i) value)
    (hSepX : outBase+n ≤ xBase ∨ xBase+3*n ≤ outBase)
    (hSepTree : outBase+n ≤ treeBase ∨ treeBase+9*(2*2^D-1) ≤ outBase) :
    Outer n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline (i+1) k final := by
  let f:=score original source sx sy
  have hValidX : i<xs.length:=by rw [hModel.x_length];exact h.query_valid
  have hLabelBound : xLabels i<n:=(hModel.x_rank i hValidX).1
  have hTreeAgree : ∀ a,treeBase ≤ a → a<treeBase+9*(2*2^D-1) → final.memory a=s.memory a:=by
    intro a ha hb
    rw [hMemory,Function.update_of_ne (by omega : a≠outBase+xLabels i)]
  have hRead : ReadsRows final.memory xBase xs:=NLAFastL1RecordReadAt.readsRows_frame s.memory final.memory xBase xs
    h.shared.read_x (by
      intro a ha
      rw [hModel.x_length] at ha
      rw [hMemory,Function.update_of_ne (by omega : xBase+a≠outBase+xLabels i)])
  have hOutputs : Processed n (i+1) outBase xLabels f baseline (candidates n source original sx sy) final.memory:=
    processed_step n i outBase xLabels f baseline _ s.memory final.memory value h.shared.outputs hResult
      (by rw [hMemory];simp) (by
        intro q hq hNe
        rw [hMemory,Function.update_of_ne (by omega : outBase+q≠outBase+xLabels i)])
  have hShared : Shared n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline (i+1) k final:={
    params:=params_execute h.shared.params he
    query_position:=hQuery
    insert_position:=hInsert
    query_pointer:=hQueryPointer
    insert_pointer:=hInsertPointer
    query_bound:=Nat.succ_le_of_lt h.query_valid
    insert_bound:=h.shared.insert_bound
    read_x:=hRead
    boundaries:=boundaries_frame (2^D) treeBase ys s.memory final.memory h.shared.boundaries hTreeAgree
    tree:=full_frame D n treeBase yLabels f (inserted xLabels k) s.memory final.memory h.shared.tree hTreeAgree
    outputs:=hOutputs}
  refine ⟨hShared,?_⟩
  intro hNext j hj
  have hNextValid : i+1<xs.length:=by rw [hModel.x_length];exact hNext
  have hMono:=NLAFastL1TreePrefixMath.key_mono xs hModel.x_scene.order i (i+1) hValidX hNextValid (by omega)
  exact (h.included j hj).trans hMono

end NLAFastL1SweepFinish
end
