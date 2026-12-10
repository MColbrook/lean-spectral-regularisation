module

public import SpectralRegularisation.Implementation.FastL1SweepParamsWork

@[expose] public section

/-! Both actually executed ways to finish the insertion prefix: the
counter reaches n, or the next stored key is strictly above the query.
The exact active prefix, including all ties, is a proved consequence. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepInsertStop
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TreeNodes NLAFastL1SweepPrefixMath
  NLAFastL1SweepSourceModel NLAFastL1SweepProgram NLAFastL1SweepRoute NLAFastL1SweepLoad
  NLAFastL1SweepLoadMeaning NLAFastL1SweepData NLAFastL1SweepParams

theorem complete_stop (n xBase outBase treeBase D source i k : ℕ) (original : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ) (baseline : ℕ → ℝ) (s : MachineState)
    (hModel : Model n source original sx sy xs ys xLabels yLabels) (hp : s.pc=14)
    (h : Inner n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k s) (hEnd : k=n) :
    ∃ final,execute sweepProgram 1 s=some final ∧ final.pc=84 ∧
      Inner n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k final ∧
      inserted xLabels k=keyPrefix xs xLabels (key (xs.getD i defaultRecord)) ∧ final.memory=s.memory := by
  have hGuard : ¬s.indices 114704<s.indices 114700:=by
    rw [h.shared.insert_position,h.shared.params.inputs.count,hEnd]
    omega
  have hStep : execute sweepProgram 1 s=some {s with pc:=84}:=by
    simpa only [if_neg hGuard] using inner_guard s hp
  refine ⟨{s with pc:=84},hStep,rfl,inner_pc h 84,?_,rfl⟩
  exact prefix_complete xs xLabels _ k hModel.x_scene.order (by rw [hModel.x_length];exact h.shared.insert_bound)
    h.included (Or.inl (hEnd.trans hModel.x_length.symm))

theorem above_stop (n xBase outBase treeBase D source i k : ℕ) (original : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ) (baseline : ℕ → ℝ) (s : MachineState)
    (hModel : Model n source original sx sy xs ys xLabels yLabels) (hp : s.pc=14)
    (h : Inner n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k s)
    (hk : k<n) (hAbove : key (xs.getD i defaultRecord)<key (xs.getD k defaultRecord)) :
    ∃ final,execute sweepProgram 3 s=some final ∧ final.pc=84 ∧
      Inner n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k final ∧
      inserted xLabels k=keyPrefix xs xLabels (key (xs.getD i defaultRecord)) ∧ final.memory=s.memory := by
  let a : MachineState:={s with pc:=15}
  let b:=nextReady a
  let final : MachineState:={b with pc:=84}
  have hGuard : s.indices 114704<s.indices 114700:=by rw [h.shared.insert_position,h.shared.params.inputs.count];exact hk
  have hFirst : execute sweepProgram 1 s=some a:=by simpa only [a,if_pos hGuard] using inner_guard s hp
  have hValidX : k<xs.length:=by rw [hModel.x_length];exact hk
  have hKey : b.registers 0=key (xs.getD k defaultRecord):=
    next_ready_value a xBase k xs defaultRecord hValidX h.shared.read_x h.shared.insert_pointer
  have hThreshold : b.registers 18=key (xs.getD i defaultRecord):=by simpa [b,nextReady,a] using h.threshold
  have hCondition : b.registers 18<b.registers 0:=by rw [hThreshold,hKey];exact hAbove
  have hBranch : execute sweepProgram 1 b=some final:=by
    simpa only [final,if_pos hCondition] using key_guard b rfl
  have hAll : execute sweepProgram 3 s=some final:=by
    rw [show 3=1+(1+1) by omega,execute_add,hFirst,Option.bind_some,execute_add,next_read_execute a rfl,Option.bind_some]
    exact hBranch
  have hShared : Shared n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k final:=
    {h.shared with params:=params_execute h.shared.params hAll}
  have hInner : Inner n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k final:={
    shared:=hShared
    query_valid:=h.query_valid
    threshold:=by simpa [final,b,nextReady,a] using h.threshold
    query_score:=by simpa [final,b,nextReady,a] using h.query_score
    included:=h.included}
  refine ⟨final,hAll,rfl,hInner,?_,rfl⟩
  exact prefix_complete xs xLabels _ k hModel.x_scene.order (by rw [hModel.x_length];exact h.shared.insert_bound)
    h.included (Or.inr hAbove)

end NLAFastL1SweepInsertStop
end
