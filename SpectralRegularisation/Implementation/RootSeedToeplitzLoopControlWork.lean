module

public import SpectralRegularisation.Implementation.RootSeedToeplitzLoopDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedToeplitzMachine
open DeterministicSpectralRegularisation NLARootSeedStages

theorem loop_header : loopProgram[0]?=some (.indexBranchLT 66006 66000 1 loopHaltPc) := rfl

theorem loop_halt : loopProgram[loopHaltPc]?=some .halt := by
  have hFirst : loopBefore.length ≤ loopHaltPc :=by change 1 ≤ 1+bodyProgram.length;omega
  simp only [loopProgram,embedProgram,List.append_assoc]
  rw [List.getElem?_append_right hFirst]
  have hNext : (bodyProgram.map (relocateInstruction loopBefore.length (.copy 0 0 0))).length ≤
      loopHaltPc-loopBefore.length := by simp [loopHaltPc,loopBefore]
  rw [List.getElem?_append_right hNext]
  have hEnd : loopHaltPc-loopBefore.length-
      (bodyProgram.map (relocateInstruction loopBefore.length (.copy 0 0 0))).length=0 := by
    simp [loopHaltPc,loopBefore]
  rw [hEnd]
  rfl

theorem loop_active (s : MachineState) (hpc : s.pc=0) (hActive : s.indices 66006 < s.indices 66000) :
    execute loopProgram 1 s=some {s with pc:=1} := by
  simp [execute,step,hpc,loop_header,hActive]

theorem loop_finished (s : MachineState) (hpc : s.pc=0) (hEnd : ¬s.indices 66006 < s.indices 66000) :
    execute loopProgram 1 s=some {s with pc:=loopHaltPc} ∧
      Halted loopProgram {s with pc:=loopHaltPc} := by
  constructor
  · simp [execute,step,hpc,loop_header,hEnd]
  · exact loop_halt

theorem body_in_loop (initial s : MachineState) (hSep : initial.indices 15+2*initial.indices 0 ≤ initial.indices 16) (hc : Cache initial s)
    (j : ℕ) (hj : s.indices 66006=j) (hjn : j < initial.indices 0) (hpc : s.pc=1) :
    ∃t f, execute loopProgram t s=some f ∧ loopProgram[f.pc]?=some (.copy 0 0 0) ∧
      t ≤ 12*initial.indices 0+26 ∧
      BodyOutput initial s f j := by
  obtain ⟨t,u,hr,ht,ho⟩:=body_runs initial {s with pc:=0} hSep (hc.pc_transfer 0) j hj hjn rfl
  have he:=embedProgram_execute loopBefore bodyProgram [.halt] (.copy 0 0 0) t {s with pc:=0} u (stages_execute hr)
  have hEntry : relocateState loopBefore.length {s with pc:=0}=s :=by
    cases s
    simp_all [loopBefore,relocateState]
  rw [hEntry] at he
  refine ⟨t,relocateState loopBefore.length u,he,
    embedProgram_halt_target loopBefore bodyProgram [.halt] (.copy 0 0 0) u (stages_halted hr),ht,?_⟩
  exact ⟨ho.cache.preserved (fun _ _ _ => rfl),ho.counter,ho.words,ho.span,ho.indices,ho.reals⟩

theorem loop_return (s : MachineState) (hs : loopProgram[s.pc]?=some (.copy 0 0 0)) :
    execute loopProgram 1 s=some {s with pc:=0} := by
  simp [execute,step,hs]

end NLARootSeedToeplitzMachine
end
