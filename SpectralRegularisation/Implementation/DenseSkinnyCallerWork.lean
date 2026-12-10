module

public import SpectralRegularisation.Implementation.DenseSkinnyRuntimeWork

@[expose] public section

noncomputable section
namespace NLADenseSkinnyCaller
open DeterministicSpectralRegularisation NLADenseSkinnyProgram NLADenseSkinnySetup
open NLADenseSkinnyGridInvariant NLADenseSkinnyRoot NLAMatrixMemoryRefinement

theorem denseSkinnyProgram_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    (denseSkinnyProgram scheme).length = address scheme 11+1 := by
  rw [program_split scheme 11 (by decide)]
  have hAfter : afterBlocks scheme 11 = [] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length scheme 11 (by decide)]
  simp [block]

theorem denseSkinnyProgram_in_caller {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (before after : Program) (stop : Instruction) (n w a b out : ℕ) (s : MachineState)
    (hpc : s.pc = before.length) (h : RawInputs n w a b out s) :
    ∃ ticks final, execute (embedProgram before (denseSkinnyProgram scheme) after stop) ticks s = some final ∧
      (embedProgram before (denseSkinnyProgram scheme) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+address scheme 11 ∧ ticks ≤ rootClock q R n w ∧
      NLADenseSkinnyTileInputs.readSkinny final.memory out n w = NLADenseSkinnyTileInputs.readDense s.memory a n*NLADenseSkinnyTileInputs.readSkinny s.memory b n w ∧
      RawInputs n w a b out final ∧
      (∀ x, (x < out ∨ out+2*n*w ≤ x) →
        (x < freshBase n w a b out ∨ workspaceEnd q R n w a b out ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1630 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let source : MachineState := {s with pc := 0}
  have hSource : RawInputs n w a b out source := ⟨h.n_eq,h.w_eq,h.left_eq,h.right_eq,h.output_eq⟩
  obtain ⟨ticks,result,he,hh,hp,ht,hValue,hRaw,hm,hi,hr⟩ := denseSkinnyProgram_correct scheme hq n w a b out source rfl hSource
  have hStart : relocateState before.length source = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have heCaller := embedProgram_execute before (denseSkinnyProgram scheme) after stop ticks source result he
  rw [hStart] at heCaller
  exact ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before (denseSkinnyProgram scheme) after stop result hh,
    congrArg (before.length+·) hp,ht,hValue,hRaw.transfer (by intro i hlo hhi;rfl),hm,hi,hr⟩

end NLADenseSkinnyCaller

