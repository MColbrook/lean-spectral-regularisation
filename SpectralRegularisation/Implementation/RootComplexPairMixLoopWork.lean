module

public import SpectralRegularisation.Implementation.RootComplexPairMixBodyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootComplexPairMix
open DeterministicSpectralRegularisation

theorem remaining_loop (mem c : ℕ → ℝ) (n a b stride k j : ℕ) (s : MachineState)
    (hpc : s.pc=2) (hCount : n=j+k) (hMeta : Meta n a b stride j s)
    (sep : CellSeparated n a b stride)
    (hMemory : s.memory=prefixMemory mem c a b stride j)
    (hReal : ∀r, 10 ≤ r → s.registers r=c r) :
    ∃f,execute mixProgram (45*k+1) s=some f ∧ Halted mixProgram f ∧
      Meta n a b stride n f ∧ f.memory=prefixMemory mem c a b stride n ∧ RegisterFrame s f := by
  induction k generalizing j s with
  | zero =>
    have hn : n=j := by omega
    obtain ⟨he,hh⟩:=finish_execute s hpc (by rw [hMeta.count,hMeta.counter];omega)
    refine ⟨{s with pc:=47},he,hh,?_,?_,⟨fun _ _ => rfl,fun _ _ => rfl⟩⟩
    · rcases hMeta with ⟨h0,h15,h16,h17,hj,h1⟩
      exact ⟨h0,h15,h16,h17,by simpa [hn] using hj,h1⟩
    · simpa [hn] using hMemory
  | succ k ih =>
    obtain ⟨u,heBody,hpcU,hMetaU,hmU,hFrameU⟩:=
      body_execute mem c n a b stride j s hpc hMeta (by omega) sep hMemory hReal
    obtain ⟨f,he,hh,hMetaF,hmF,hFrameF⟩:=
      ih (j+1) u hpcU (by omega) hMetaU hmU
        (fun r hr => (hFrameU.registers r hr).trans (hReal r hr))
    refine ⟨f,?_,hh,hMetaF,hmF,hFrameU.trans hFrameF⟩
    rw [show 45*(k+1)+1=45+(45*k+1) by omega,execute_add,heBody]
    exact he

end NLARootComplexPairMix
end
