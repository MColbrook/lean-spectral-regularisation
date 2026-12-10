module

public import SpectralRegularisation.Implementation.IndividualCoordinateThresholdStateWork

@[expose] public section

/-! The actual finite read-only scan loop; every guard and increment is charged. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualCoordinateThreshold
open DeterministicSpectralRegularisation

theorem scan_loop (initial : MachineState) (remaining done : ℕ) (s : MachineState)
    (hTotal : done+remaining=2*(initial.indices 110000)^2) (hp : s.pc=8)
    (h : ScanInvariant initial done s) :
    ∃ final,execute thresholdProgram (10*remaining+1) s=some final ∧
      final.pc=18 ∧ ScanInvariant initial (2*(initial.indices 110000)^2) final := by
  induction remaining generalizing done s with
  | zero =>
    have hDone : done=2*(initial.indices 110000)^2 := by omega
    subst done
    refine ⟨{s with pc:=18},?_,rfl,⟨h.count,h.counter,h.one,h.left,h.right,h.sum,h.indices,h.reals,h.memory⟩⟩
    simp [execute,step,thresholdProgram,hp,h.counter,h.count]
  | succ remaining ih =>
    have hLess : done<2*(initial.indices 110000)^2 := by omega
    have hGuard : execute thresholdProgram 1 s=some {s with pc:=9} := by
      simp [execute,step,thresholdProgram,hp,h.counter,h.count,hLess]
    have hBody:=scan_body {s with pc:=9} rfl h.one
    have hReset : ScanInvariant initial done {s with pc:=9} :=
      ⟨h.count,h.counter,h.one,h.left,h.right,h.sum,h.indices,h.reals,h.memory⟩
    have hNext : ScanInvariant initial (done+1) (scanBody {s with pc:=9}) :=
      ScanInvariant.next hReset
    obtain ⟨final,he,hpc,hFinal⟩:=ih (done+1) (scanBody {s with pc:=9}) (by omega) rfl hNext
    have hFirst:=NLAScalarTrialSelector.execute_trans thresholdProgram 1 9 s {s with pc:=9}
      (scanBody {s with pc:=9}) hGuard hBody
    have hAll:=NLAScalarTrialSelector.execute_trans thresholdProgram (1+9) (10*remaining+1)
      s (scanBody {s with pc:=9}) final hFirst he
    exact ⟨final,by simpa only [show (1+9)+(10*remaining+1)=10*(remaining+1)+1 by omega] using hAll,hpc,hFinal⟩

end NLAIndividualCoordinateThreshold
end
