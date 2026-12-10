module

public import SpectralRegularisation.Implementation.NodewiseMaterializeValuesWork

@[expose] public section

noncomputable section
namespace NLANodewiseMaterializeRoot
open DeterministicSpectralRegularisation NLANodewiseQuotient
  NLANodewiseMaterializeProgram NLANodewiseMaterializeGeometry
  NLANodewiseMaterializeExecution NLANodewiseMaterializeValues

def rootClock (n : ℕ) : ℕ := n*(37*n+4)+4

theorem rootClock_quadratic (n : ℕ) : rootClock n ≤ 45*(max 1 n)^2 := by
  by_cases hn : n = 0
  · subst n;norm_num [rootClock]
  · have hOne : 1 ≤ n := by omega
    rw [max_eq_right hOne]
    dsimp [rootClock]
    nlinarith

/-- All addresses, both nested loops and both guarded real divisions are actual
machine execution. Promises concern only ordinary input memory and disjoint
buffers; no precomputed quotient/difference/count/execution input is supplied. -/
theorem materializeProgram_correct (s : MachineState) (hpc : s.pc = 0)
    (hSep : separated s) (hApart : nodesApart s) :
    ∃ ticks final, execute materializeProgram ticks s = some final ∧
      ticks ≤ rootClock (s.indices 0) ∧ Halted materializeProgram final ∧ final.pc = 43 ∧
      (∀ i < s.indices 0, ∀ j < s.indices 0,
        complexWord final.memory (s.indices 23+2*(i*s.indices 0+j)) =
          targetValue s i j) ∧
      (∀ a, ¬outputWord s a → final.memory a = s.memory a) ∧ fixedIndices s final ∧
      (∀ i, 24 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  have hFixReady : fixedIndices s (ready s) := by
    simp [fixedIndices,ready]
  have hSepReady := separated_transfer s (ready s) hFixReady hSep
  have hApartReady := nodesApart_transfer s (ready s) hFixReady (by intro a ha;rfl) hApart
  obtain ⟨ticks,he,ht,hp,h4,h1,h7,hFix,hSepFinal,hApartFinal,hm,hi,hr⟩ :=
    rowFold_execution (s.indices 0) (s.indices 0) (ready s) rfl rfl (by simp [ready])
      (by simp [ready]) (by simp [ready]) hSepReady hApartReady
  let final := rowFold (s.indices 0) (s.indices 0) (ready s)
  have hFixed : fixedIndices s final := fixedIndices_trans s (ready s) final hFixReady hFix
  refine ⟨3+ticks,final,?_,by dsimp [rootClock];omega,?_,hp,?_,?_,hFixed,?_,?_⟩
  · rw [execute_add,setup_execute s hpc,Option.bind_some]
    exact he
  · change materializeProgram[final.pc]? = some Instruction.halt
    rw [hp]
    rfl
  · intro i hi' j hj'
    have hv := rowFold_values (s.indices 0) (s.indices 0) (ready s) rfl
      (by simp [ready]) (by simp [ready]) (by simp [ready]) hSepReady hApartReady i hi' j hj'
    have hZero : (ready s).indices 4 = 0 := by simp [ready]
    rw [hZero] at hv
    simp only [Nat.zero_le,ite_true] at hv
    change readOutput final i j = targetValue (ready s) i j at hv
    have hTarget : targetValue (ready s) i j = targetValue s i j := rfl
    have hRead : readOutput final i j = complexWord final.memory
        (s.indices 23+2*(i*s.indices 0+j)) := by
      unfold readOutput
      rw [hFixed.1,hFixed.2.2.2.2]
    rw [←hRead]
    exact hv.trans hTarget
  · intro a ha
    exact hm a (fun hb => ha ((outputWord_transfer s (ready s) hFixReady a).mp hb))
  · intro i hi'
    exact (hi i hi').trans (by simp [ready,show i ≠ 1 by omega,show i ≠ 4 by omega,show i ≠ 7 by omega])
  · intro i hi';exact hr i hi'

theorem materializeProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc = before.length)
    (hSep : separated s) (hApart : nodesApart s) :
    ∃ ticks final, execute (embedProgram before materializeProgram after stop) ticks s = some final ∧
      ticks ≤ rootClock (s.indices 0) ∧
      (embedProgram before materializeProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+43 ∧
      (∀ i < s.indices 0, ∀ j < s.indices 0,
        complexWord final.memory (s.indices 23+2*(i*s.indices 0+j)) = targetValue s i j) ∧
      (∀ a, ¬outputWord s a → final.memory a = s.memory a) ∧ fixedIndices s final ∧
      (∀ i, 24 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨ticks,final,he,ht,hh,hp,hv,hm,hi,hih,hrr⟩ := materializeProgram_correct source rfl hSep hApart
  have hStart : relocateState before.length source = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have he' := embedProgram_execute before materializeProgram after stop ticks source final he
  rw [hStart] at he'
  exact ⟨ticks,relocateState before.length final,he',ht,
    embedProgram_halt_target before materializeProgram after stop final hh,
    congrArg (before.length+·) hp,hv,hm,hi,hih,hrr⟩

theorem displacement_entry {n : ℕ} (a b : Fin n → ℂ)
    (M Z : Matrix (Fin n) (Fin n) ℂ)
    (hDisp : Matrix.diagonal a*M-M*Matrix.diagonal b = Z)
    (hApart : ∀ i j, a i ≠ b j) (i j : Fin n) : Z i j/(a i-b j) = M i j := by
  have he := congrArg (fun Q => Q i j) hDisp
  simp only [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal] at he
  rw [←he]
  have hd : a i-b j ≠ 0 := sub_ne_zero.mpr (hApart i j)
  field_simp

end NLANodewiseMaterializeRoot
