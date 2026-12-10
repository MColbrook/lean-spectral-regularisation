module

public import SpectralRegularisation.Implementation.NodewiseCompleteValuesWork

@[expose] public section

noncomputable section
namespace NLANodewiseCompleteRoot
open DeterministicSpectralRegularisation NLANodewiseQuotient
  NLANodewiseCompleteProgram NLANodewiseCompleteGeometry
  NLANodewiseCompleteExecution NLANodewiseCompleteValues

def rootClock (n : ℕ) : ℕ := n*(49*n+4)+4

theorem rootClock_quadratic (n : ℕ) : rootClock n ≤ 57*(max 1 n)^2 := by
  by_cases hn : n = 0
  · subst n;norm_num [rootClock]
  · have hOne : 1 ≤ n := by omega
    rw [max_eq_right hOne]
    dsimp [rootClock]
    nlinarith

/-- All addresses, both nested loops, actual node comparisons and guarded divisions are actual
machine execution. Promises concern only ordinary input memory and disjoint
buffers; no precomputed quotient/difference/count/execution input is supplied. -/
theorem completeProgram_correct (s : MachineState) (hpc : s.pc = 0)
    (hSep : separated s) :
    ∃ ticks final, execute completeProgram ticks s = some final ∧
      ticks ≤ rootClock (s.indices 0) ∧ Halted completeProgram final ∧ final.pc = 61 ∧
      (∀ i < s.indices 0, ∀ j < s.indices 0,
        complexWord final.memory (s.indices 23+2*(i*s.indices 0+j)) =
          targetValue s i j) ∧
      (∀ a, ¬outputWord s a → final.memory a = s.memory a) ∧ fixedIndices s final ∧
      (∀ i, 25 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  have hFixReady : fixedIndices s (ready s) := by
    simp [fixedIndices,ready]
  have hSepReady := separated_transfer s (ready s) hFixReady hSep
  obtain ⟨ticks,he,ht,hp,h4,h1,h7,hFix,hSepFinal,hm,hi,hr⟩ :=
    rowFold_execution (s.indices 0) (s.indices 0) (ready s) rfl rfl (by simp [ready])
      (by simp [ready]) (by simp [ready]) hSepReady
  let final := rowFold (s.indices 0) (s.indices 0) (ready s)
  have hFixed : fixedIndices s final := fixedIndices_trans s (ready s) final hFixReady hFix
  refine ⟨3+ticks,final,?_,by dsimp [rootClock];omega,?_,hp,?_,?_,hFixed,?_,?_⟩
  · rw [execute_add,setup_execute s hpc,Option.bind_some]
    exact he
  · change completeProgram[final.pc]? = some Instruction.halt
    rw [hp]
    rfl
  · intro i hi' j hj'
    have hv := rowFold_values (s.indices 0) (s.indices 0) (ready s) rfl
      (by simp [ready]) (by simp [ready]) (by simp [ready]) hSepReady i hi' j hj'
    have hZero : (ready s).indices 4 = 0 := by simp [ready]
    rw [hZero] at hv
    simp only [Nat.zero_le,ite_true] at hv
    change readOutput final i j = targetValue (ready s) i j at hv
    have hTarget : targetValue (ready s) i j = targetValue s i j := rfl
    have hRead : readOutput final i j = complexWord final.memory
        (s.indices 23+2*(i*s.indices 0+j)) := by
      unfold readOutput
      rw [hFixed.1,hFixed.2.2.2.2.1]
    rw [←hRead]
    exact hv.trans hTarget
  · intro a ha
    exact hm a (fun hb => ha ((outputWord_transfer s (ready s) hFixReady a).mp hb))
  · intro i hi'
    exact (hi i hi').trans (by simp [ready,show i ≠ 1 by omega,show i ≠ 4 by omega,show i ≠ 7 by omega])
  · intro i hi';exact hr i hi'

theorem completeProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc = before.length)
    (hSep : separated s) :
    ∃ ticks final, execute (embedProgram before completeProgram after stop) ticks s = some final ∧
      ticks ≤ rootClock (s.indices 0) ∧
      (embedProgram before completeProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+61 ∧
      (∀ i < s.indices 0, ∀ j < s.indices 0,
        complexWord final.memory (s.indices 23+2*(i*s.indices 0+j)) = targetValue s i j) ∧
      (∀ a, ¬outputWord s a → final.memory a = s.memory a) ∧ fixedIndices s final ∧
      (∀ i, 25 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨ticks,final,he,ht,hh,hp,hv,hm,hi,hih,hrr⟩ := completeProgram_correct source rfl hSep
  have hStart : relocateState before.length source = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have he' := embedProgram_execute before completeProgram after stop ticks source final he
  rw [hStart] at he'
  exact ⟨ticks,relocateState before.length final,he',ht,
    embedProgram_halt_target before completeProgram after stop final hh,
    congrArg (before.length+·) hp,hv,hm,hi,hih,hrr⟩

theorem diagonal_completion_entry {n : ℕ} (a : Fin n → ℂ)
    (M Z : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (hDisp : Matrix.diagonal a*M-M*Matrix.diagonal a = Z)
    (hInjective : Function.Injective a) (hDiagonal : ∀ i, d i = M i i) (i j : Fin n) :
    (if a i = a j then d i else Z i j/(a i-a j)) = M i j := by
  by_cases hEq : a i = a j
  · have hij : i = j := hInjective hEq
    subst j
    simpa using hDiagonal i
  · rw [if_neg hEq]
    have he := congrArg (fun Q => Q i j) hDisp
    simp only [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal] at he
    rw [←he]
    have hd : a i-a j ≠ 0 := sub_ne_zero.mpr hEq
    field_simp

/-- Equal-node displacement materialization from ordinary numerator, node and
diagonal tables. The diagonal is explicit input data; its computation is not
included in this primitive's quadratic clock. -/
theorem completeProgram_recovers_equal_node_matrix (s : MachineState) (hpc : s.pc = 0)
    (hSep : separated s) (hSameNodes : s.indices 22 = s.indices 21)
    (M : Matrix (Fin (s.indices 0)) (Fin (s.indices 0)) ℂ)
    (hInjective : Function.Injective (fun i : Fin (s.indices 0) =>
      complexWord s.memory (s.indices 21+2*i.val)))
    (hDiagonal : ∀ i : Fin (s.indices 0), complexWord s.memory (s.indices 24+2*i.val) = M i i)
    (hDisp : Matrix.diagonal (fun i : Fin (s.indices 0) => complexWord s.memory (s.indices 21+2*i.val))*M-
      M*Matrix.diagonal (fun i : Fin (s.indices 0) => complexWord s.memory (s.indices 21+2*i.val)) =
      fun i j => complexWord s.memory (s.indices 20+2*(i.val*s.indices 0+j.val))) :
    ∃ ticks final, execute completeProgram ticks s = some final ∧
      ticks ≤ rootClock (s.indices 0) ∧ Halted completeProgram final ∧ final.pc = 61 ∧
      (∀ i j : Fin (s.indices 0),
        complexWord final.memory (s.indices 23+2*(i.val*s.indices 0+j.val)) = M i j) ∧
      (∀ a, ¬outputWord s a → final.memory a = s.memory a) ∧ fixedIndices s final ∧
      (∀ i, 25 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks,final,he,ht,hh,hp,hv,hm,hi,hih,hrr⟩ := completeProgram_correct s hpc hSep
  refine ⟨ticks,final,he,ht,hh,hp,?_,hm,hi,hih,hrr⟩
  intro i j
  rw [hv i.val i.isLt j.val j.isLt]
  have hEntry := diagonal_completion_entry
    (fun i : Fin (s.indices 0) => complexWord s.memory (s.indices 21+2*i.val))
    M (fun i j => complexWord s.memory (s.indices 20+2*(i.val*s.indices 0+j.val)))
    (fun i => complexWord s.memory (s.indices 24+2*i.val)) hDisp hInjective hDiagonal i j
  simpa only [targetValue,hSameNodes] using hEntry

end NLANodewiseCompleteRoot

