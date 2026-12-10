module

public import SpectralRegularisation.Implementation.RootSeedToeplitzLoopControlWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedToeplitzMachine
open DeterministicSpectralRegularisation

def iterationClock (N : ℕ) : ℕ := 12*N+28

theorem loop_correct (initial s : MachineState) (hSep : initial.indices 15+2*initial.indices 0 ≤ initial.indices 16) (j : ℕ)
    (h : LoopData initial s j) (hj : j ≤ initial.indices 0) (hpc : s.pc=0) :
    ∃t f, execute loopProgram t s=some f ∧ Halted loopProgram f ∧
      t ≤ (initial.indices 0-j)*iterationClock (initial.indices 0)+1 ∧ LoopData initial f (initial.indices 0) := by
  have aux : ∀m, ∀(j : ℕ) (s : MachineState), initial.indices 0-j=m →
      LoopData initial s j → j ≤ initial.indices 0 → s.pc=0 →
      ∃t f, execute loopProgram t s=some f ∧ Halted loopProgram f ∧
        t ≤ m*iterationClock (initial.indices 0)+1 ∧ LoopData initial f (initial.indices 0) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro j s hm hd hj hpc
      by_cases hActive : j < initial.indices 0
      · have ha : s.indices 66006 < s.indices 66000 :=by rw [hd.counter,hd.cache.count];exact hActive
        have heA:=loop_active s hpc ha
        obtain ⟨tb,u,heB,hsB,htB,ho⟩:=body_in_loop initial {s with pc:=1} hSep
          (hd.cache.pc_transfer 1) j hd.counter hActive rfl
        have heR:=loop_return u hsB
        have heRound : execute loopProgram (1+tb+1) s=some {u with pc:=0} :=
          NLAScalarTrialSelector.execute_trans _ (1+tb) 1 s u _
            (NLAScalarTrialSelector.execute_trans _ 1 tb s _ u heA heB) heR
        have hNext : LoopData initial {u with pc:=0} (j+1):=
          (loop_data_next (hd.pc_transfer 1) hSep hActive ho).pc_transfer 0
        have hSmall : initial.indices 0-(j+1) < m:=by omega
        obtain ⟨tr,f,heRest,hh,htr,hf⟩:=ih _ hSmall (j+1) {u with pc:=0} rfl hNext (by omega) rfl
        have hRound : 1+tb+1 ≤ iterationClock (initial.indices 0) :=by unfold iterationClock;omega
        have hFuel : m=(initial.indices 0-(j+1))+1:=by omega
        refine ⟨1+tb+1+tr,f,NLAScalarTrialSelector.execute_trans _ _ _ _ _ _ heRound heRest,hh,?_,hf⟩
        calc
          _≤ iterationClock (initial.indices 0)+((initial.indices 0-(j+1))*iterationClock (initial.indices 0)+1) :=
            Nat.add_le_add hRound htr
          _=m*iterationClock (initial.indices 0)+1 :=by rw [hFuel];ring
      · have hEnd : j=initial.indices 0:=by omega
        have ha : ¬s.indices 66006 < s.indices 66000 :=by rw [hd.counter,hd.cache.count];omega
        obtain ⟨he,hh⟩:=loop_finished s hpc ha
        refine ⟨1,{s with pc:=loopHaltPc},he,hh,by omega,?_⟩
        simpa only [hEnd] using hd.pc_transfer loopHaltPc
  exact aux _ j s rfl h hj hpc

end NLARootSeedToeplitzMachine
end
