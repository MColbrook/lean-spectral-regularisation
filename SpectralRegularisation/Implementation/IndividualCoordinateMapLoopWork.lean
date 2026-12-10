module

public import SpectralRegularisation.Implementation.IndividualCoordinateMapInvariantWork

@[expose] public section

/-! Complete charged count loop for the physical complex-word map. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualCoordinateMap
open DeterministicSpectralRegularisation

theorem map_loop (initial : MachineState) (remaining done : ℕ) (s : MachineState)
    (hTotal : done+remaining=initial.indices 110200) (hp : s.pc=4)
    (h : Invariant initial done s)
    (hLayout : initial.indices 110202+2*initial.indices 110200 ≤ initial.indices 110201 ∨
      initial.indices 110201+2*initial.indices 110200 ≤ initial.indices 110202 ∨
      initial.indices 110201=initial.indices 110202) :
    ∃ final,execute mapProgram (17*remaining+1) s=some final ∧
      final.pc=23 ∧ Invariant initial (initial.indices 110200) final := by
  induction remaining generalizing done s with
  | zero =>
    have hDone : done=initial.indices 110200 := by omega
    subst done
    have hCount:=h.indices 110200 (by decide) (by decide) (by decide) (by decide)
    refine ⟨{s with pc:=23},?_,rfl,h.pc_transfer 23⟩
    simp [execute,step,mapProgram,hp,h.counter,hCount]
  | succ remaining ih =>
    have hLess : done< initial.indices 110200 := by omega
    have hCount:=h.indices 110200 (by decide) (by decide) (by decide) (by decide)
    have hGuard : execute mapProgram 1 s=some {s with pc:=5} := by
      simp [execute,step,mapProgram,hp,h.counter,hCount,hLess]
    have hBody:=body_correct {s with pc:=5} rfl h.one
    have hNext : Invariant initial (done+1) (bodyResult {s with pc:=5}) :=
      (h.pc_transfer 5).next hLayout hLess
    obtain ⟨final,he,hpc,hFinal⟩:=ih (done+1) (bodyResult {s with pc:=5}) (by omega) rfl hNext
    have hFirst:=NLAScalarTrialSelector.execute_trans mapProgram 1 16 s {s with pc:=5}
      (bodyResult {s with pc:=5}) hGuard hBody
    have hAll:=NLAScalarTrialSelector.execute_trans mapProgram (1+16) (17*remaining+1)
      s (bodyResult {s with pc:=5}) final hFirst he
    exact ⟨final,by simpa only [show (1+16)+(17*remaining+1)=17*(remaining+1)+1 by omega] using hAll,hpc,hFinal⟩

end NLAIndividualCoordinateMap
end
