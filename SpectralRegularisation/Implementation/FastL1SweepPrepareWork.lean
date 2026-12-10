module

public import SpectralRegularisation.Implementation.FastL1SweepParamsWork

@[expose] public section

/-! Actual outer guard and cached-query preparation. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepPrepare
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TreeNodes
  NLAFastL1SweepProgram NLAFastL1SweepRoute NLAFastL1SweepLoad NLAFastL1SweepLoadMeaning
  NLAFastL1SweepSourceModel NLAFastL1SweepData NLAFastL1SweepParams

theorem prepare_query (n xBase outBase treeBase D source i k : ℕ) (original : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ) (baseline : ℕ → ℝ) (s : MachineState)
    (hModel : Model n source original sx sy xs ys xLabels yLabels) (hp : s.pc=9)
    (h : Outer n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k s)
    (hi : i<n) :
    ∃ final,execute sweepProgram 5 s=some final ∧ final.pc=14 ∧
      Inner n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k final ∧
      final.memory=s.memory := by
  let ready:=queryReady {s with pc:=10}
  have hGuard : s.indices 114703<s.indices 114700:=by
    rw [h.shared.query_position,h.shared.params.inputs.count]
    exact hi
  have hFirst : execute sweepProgram 1 s=some {s with pc:=10}:=by
    simpa only [if_pos hGuard] using outer_guard s hp
  have hLoad:=prepare_query_execute {s with pc:=10} rfl h.shared.params.two
  have hAll : execute sweepProgram 5 s=some ready:=by
    rw [show 5=1+4 by omega,execute_add,hFirst,Option.bind_some]
    exact hLoad
  have hValidX : i<xs.length:=by rw [hModel.x_length];exact hi
  obtain ⟨hThreshold,hScore⟩:=query_ready_values {s with pc:=10} xBase i xs defaultRecord
    hValidX h.shared.read_x h.shared.query_pointer
  have hShared : Shared n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k ready:=by
    refine {
      params:=params_execute h.shared.params hAll
      query_position:=?_
      insert_position:=?_
      query_pointer:=?_
      insert_pointer:=?_
      query_bound:=h.shared.query_bound
      insert_bound:=h.shared.insert_bound
      read_x:=h.shared.read_x
      boundaries:=h.shared.boundaries
      tree:=h.shared.tree
      outputs:=h.shared.outputs}
    · simpa [ready,queryReady] using h.shared.query_position
    · simpa [ready,queryReady] using h.shared.insert_position
    · simpa [ready,queryReady] using h.shared.query_pointer
    · simpa [ready,queryReady] using h.shared.insert_pointer
  exact ⟨ready,hAll,rfl,⟨hShared,hi,hThreshold,hScore.trans
    (x_value n source original sx sy xs ys xLabels yLabels hModel i hValidX),h.included hi⟩,rfl⟩

end NLAFastL1SweepPrepare
end
