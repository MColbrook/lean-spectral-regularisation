module

public import SpectralRegularisation.Implementation.FastL1SweepFinishWork

@[expose] public section

/-! An empty flagged query performs no decoder or heap write, but still
finishes the current original label and charges its return/advance. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepQueryEmpty
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TreeNodes
  NLAFastL1GeneratedPointMath NLAFastL1SweepCandidates NLAFastL1SweepOutputMath NLAFastL1SweepPrefixMath
  NLAFastL1SweepSourceModel NLAFastL1SweepProgram NLAFastL1SweepRoute NLAFastL1SweepData NLAFastL1SweepFinish

theorem current_pending (n xBase outBase treeBase D source i k : ℕ) (original : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ) (baseline : ℕ → ℝ) (s : MachineState)
    (hModel : Model n source original sx sy xs ys xLabels yLabels)
    (h : Inner n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k s) :
    xLabels i<n ∧ xLabels i∉inserted xLabels i ∧ s.memory (outBase+xLabels i)=baseline (xLabels i) := by
  have hi : i<xs.length:=by rw [hModel.x_length];exact h.query_valid
  have hBound : xLabels i<n:=(hModel.x_rank i hi).1
  have hInj : ∀ a,a<n → ∀ b,b<n → xLabels a=xLabels b → a=b:=by
    intro a ha b hb hEq
    exact hModel.x_scene.injective a (by rw [hModel.x_length];exact ha) b (by rw [hModel.x_length];exact hb) hEq
  have hFresh:=current_fresh xLabels n i h.query_valid hInj
  exact ⟨hBound,hFresh,(h.shared.outputs (xLabels i) hBound).2 hFresh⟩

theorem empty_query_tail (n xBase outBase treeBase D source i k : ℕ) (original : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ) (baseline : ℕ → ℝ) (s : MachineState)
    (hModel : Model n source original sx sy xs ys xLabels yLabels)
    (h : Inner n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k s)
    (hFetch : sweepProgram[s.pc]?=some (.branchLT 23 12 151 175)) (hFlag : s.registers 12=0)
    (hEmpty : candidates n source original sx sy (xLabels i)=∅)
    (hSepX : outBase+n ≤ xBase ∨ xBase+3*n ≤ outBase)
    (hSepTree : outBase+n ≤ treeBase ∨ treeBase+9*(2*2^D-1) ≤ outBase) :
    ∃ final,execute sweepProgram 3 s=some final ∧ final.pc=9 ∧
      Outer n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline (i+1) k final ∧
      final.memory=s.memory := by
  let a : MachineState:={s with pc:=175}
  let final:=afterQuery a
  have hCondition : ¬s.registers 23<s.registers 12:=by simp [h.shared.params.real_zero,hFlag]
  have hBranch : execute sweepProgram 1 s=some a:=by
    simpa only [a,if_neg hCondition] using prefix_return s hFetch
  have hAdvance:=query_advance a rfl h.shared.params.one h.shared.params.three
  have hAll : execute sweepProgram 3 s=some final:=by
    rw [show 3=1+2 by omega,execute_add,hBranch,Option.bind_some]
    exact hAdvance
  obtain ⟨hBound,hFresh,hOld⟩:=current_pending n xBase outBase treeBase D source i k original sx sy xs ys xLabels yLabels baseline s hModel h
  have hMemory : final.memory=Function.update s.memory (outBase+xLabels i) (baseline (xLabels i)):=by
    change s.memory=Function.update s.memory (outBase+xLabels i) (baseline (xLabels i))
    rw [←hOld]
    simp
  have hOuter:=finish_outer n xBase outBase treeBase D source i k original sx sy xs ys xLabels yLabels baseline s final 3 (baseline (xLabels i))
    hModel h hAll
    (by simp [final,afterQuery,a,h.shared.query_position])
    (by simpa [final,afterQuery,a] using h.shared.insert_position)
    (by simp [final,afterQuery,a,h.shared.query_pointer,Nat.mul_add,Nat.add_assoc])
    (by simpa [final,afterQuery,a] using h.shared.insert_pointer)
    hMemory (empty_result _ baseline _ (xLabels i) hEmpty) hSepX hSepTree
  exact ⟨final,hAll,rfl,hOuter,rfl⟩

end NLAFastL1SweepQueryEmpty
end
