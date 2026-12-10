module

public import SpectralRegularisation.Implementation.RootSeedClippingInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedClippingMachine
open DeterministicSpectralRegularisation

theorem loop_correct (initial s : MachineState) (k : ℕ) (h : LoopInvariant initial s k)
    (hk : k ≤ initial.indices 0-1) :
    ∃t f, execute clipProgram t s=some f ∧ Halted clipProgram f ∧
      t ≤ 13*(initial.indices 0-1-k)+2 ∧ Output initial f := by
  have aux : ∀m, ∀(k : ℕ) (s : MachineState), initial.indices 0-1-k=m →
      LoopInvariant initial s k → k ≤ initial.indices 0-1 →
      ∃t f, execute clipProgram t s=some f ∧ Halted clipProgram f ∧ t ≤ 13*m+2 ∧ Output initial f := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro k s hm h hk
      have hCount : s.indices 0=initial.indices 0:=h.indices 0 (by left;omega)
      have heta : s.registers 88=initial.registers 88:=h.reals 88 (by omega)
      have hthreshold : s.registers 4=(s.registers 88)^2 :=
        h.threshold.trans (congrArg (fun x : ℝ => x^2) heta.symm)
      by_cases hactive : k < initial.indices 0-1
      · have ha : s.indices 48802+1 < s.indices 0 := by rw [h.counter,hCount];omega
        have he:=iteration_execute s h.pc h.one h.zero hthreshold ha
        have hSmall : initial.indices 0-1-(k+1) < m:=by omega
        obtain ⟨t,f,heRest,hh,ht,ho⟩:=ih _ hSmall (k+1) (iterationState s) rfl h.next (by omega)
        have hTicks:=iteration_ticks_bound s
        have hFuel : m=(initial.indices 0-1-(k+1))+1:=by omega
        refine ⟨iterationTicks s+t,f,NLARootComplexPairMix.execute_join he heRest,hh,?_,ho⟩
        rw [hFuel]
        omega
      · have hEnd : k=initial.indices 0-1:=by omega
        have hs : ¬s.indices 48802+1 < s.indices 0 := by rw [h.counter,hCount];omega
        obtain ⟨he,hh⟩:=halted_execute s h.pc h.one hs
        have hf:=halted_frame s
        refine ⟨2,haltedState s,he,hh,by omega,?_⟩
        constructor
        · exact hf.1.trans (by simpa only [hEnd] using h.memory)
        · intro r hr
          exact (congrFun hf.2.1 r).trans (h.reals r hr)
        · intro i hi
          exact (hf.2.2 i (by omega)).trans (h.indices i hi)
  exact aux _ k s rfl h hk

theorem clipProgram_correct (s : MachineState) (hpc : s.pc=0) :
    ∃t f, execute clipProgram t s=some f ∧ Halted clipProgram f ∧
      t ≤ 13*s.indices 0+11 ∧ Output s f := by
  have heS:=setup_execute s hpc
  obtain ⟨t,f,he,hh,ht,ho⟩:=loop_correct s (setupState s) 0 (setup_invariant s) (by omega)
  refine ⟨9+t,f,NLARootComplexPairMix.execute_join heS he,hh,?_,ho⟩
  have hPred : s.indices 0-1 ≤ s.indices 0:=Nat.sub_le _ _
  omega

end NLARootSeedClippingMachine
end
