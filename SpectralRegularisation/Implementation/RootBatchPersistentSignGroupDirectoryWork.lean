module

public import SpectralRegularisation.Implementation.RootBatchQRSignAllGroupScheduleWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
structure SignGroupDirectory {n:ℕ}(levels:Fin n→ℕ)(s:MachineState):Prop where
  count:s.indices 180012=groupCount levels
  span:s.indices 180013+5*n≤s.indices 31
  rows:∀g,StoredRun levels (s.indices 180013) g s.memory
theorem SignGroupDirectory.retain {n:ℕ}{levels:Fin n→ℕ}{a f:MachineState}(h:SignGroupDirectory levels a)
    (count:f.indices 180012=a.indices 180012)(ptr:f.indices 180013=a.indices 180013)
    (up:a.indices 31≤f.indices 31)(mem:∀x,x<a.indices 31 → f.memory x=a.memory x):SignGroupDirectory levels f:=by
  have bound:=count_le_dimension levels
  have full:=h.span
  exact ⟨count.trans h.count,by rw [ptr];exact full.trans up,fun g=>by rw [ptr];exact sign_stored_run_frame _ _ _ g (by omega) mem (h.rows g)⟩
end NLARootBatch.MomentConstruction
end
