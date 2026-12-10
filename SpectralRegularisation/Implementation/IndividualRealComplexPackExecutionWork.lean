module

public import SpectralRegularisation.Implementation.IndividualRealComplexPackInvariantWork

@[expose] public section

/-! Complete actual charged packing loop, including the zero-count case. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualRealComplexPack
open DeterministicSpectralRegularisation NLAComplexSelectionMemory

theorem pack_loop (initial : MachineState) (remaining done : ℕ) (s : MachineState)
    (hTotal : done+remaining=initial.indices 110300) (hp : s.pc=5)
    (h : Invariant initial done s)
    (hLayout : initial.indices 110302+2*initial.indices 110300 ≤ initial.indices 110301 ∨
      initial.indices 110301+initial.indices 110300 ≤ initial.indices 110302) :
    ∃ final,execute packProgram (8*remaining+1) s=some final ∧
      final.pc=13 ∧ Invariant initial (initial.indices 110300) final := by
  induction remaining generalizing done s with
  | zero =>
    have hDone : done=initial.indices 110300 := by omega
    subst done
    have hCount:=h.indices 110300 (by decide) (by decide) (by decide) (by decide)
    refine ⟨{s with pc:=13},?_,rfl,h.pc_transfer 13⟩
    simp [execute,step,packProgram,hp,h.counter,hCount]
  | succ remaining ih =>
    have hLess : done < initial.indices 110300 := by omega
    have hCount:=h.indices 110300 (by decide) (by decide) (by decide) (by decide)
    have hGuard : execute packProgram 1 s=some {s with pc:=6} := by
      simp [execute,step,packProgram,hp,h.counter,hCount,hLess]
    have hBody:=body_correct {s with pc:=6} rfl h.one h.zero
    have hNext : Invariant initial (done+1) (bodyResult {s with pc:=6}) :=
      (h.pc_transfer 6).next hLayout hLess
    obtain ⟨final,he,hpc,hFinal⟩:=ih (done+1) (bodyResult {s with pc:=6}) (by omega) rfl hNext
    have hFirst:=NLAScalarTrialSelector.execute_trans packProgram 1 7 s {s with pc:=6}
      (bodyResult {s with pc:=6}) hGuard hBody
    have hAll:=NLAScalarTrialSelector.execute_trans packProgram (1+7) (8*remaining+1)
      s (bodyResult {s with pc:=6}) final hFirst he
    exact ⟨final,by simpa only [show (1+7)+(8*remaining+1)=8*(remaining+1)+1 by omega] using hAll,hpc,hFinal⟩

theorem packProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hLayout : initial.indices 110302+2*initial.indices 110300 ≤ initial.indices 110301 ∨
      initial.indices 110301+initial.indices 110300 ≤ initial.indices 110302) :
    ∃ final,execute packProgram (8*initial.indices 110300+6) initial=some final ∧
      Halted packProgram final ∧ final.pc=13 ∧
      (∀ j,j < initial.indices 110300 →
        word final.memory (initial.indices 110302) j=
          (initial.memory (initial.indices 110301+j):ℂ)) ∧
      (∀ address,address < initial.indices 110302 ∨ initial.indices 110302+2*initial.indices 110300 ≤ address →
        final.memory address=initial.memory address) ∧
      (∀ i,i≠110310 → i≠110311 → i≠110313 → i≠110314 → final.indices i=initial.indices i) ∧
      (∀ r,2 ≤ r → final.registers r=initial.registers r) := by
  obtain ⟨final,heLoop,hpc,hInv⟩:=pack_loop initial (initial.indices 110300) 0 (ready initial)
    (by omega) rfl (ready_invariant initial) hLayout
  have heAll:=NLAScalarTrialSelector.execute_trans packProgram 5 (8*initial.indices 110300+1)
    initial (ready initial) final (setup_correct initial hp) heLoop
  refine ⟨final,?_,?_,hpc,hInv.words,hInv.memory,hInv.indices,hInv.reals⟩
  · simpa only [show 5+(8*initial.indices 110300+1)=8*initial.indices 110300+6 by omega] using heAll
  · change packProgram[final.pc]?=some .halt
    rw [hpc]
    rfl


end NLAIndividualRealComplexPack
end
