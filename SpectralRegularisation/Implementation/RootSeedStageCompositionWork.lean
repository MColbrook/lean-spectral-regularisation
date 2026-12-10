module

public import SpectralRegularisation.Implementation.RootSeedStagesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedStages
open DeterministicSpectralRegularisation

def shiftedFinal (ps : List Program) (f : MachineState) : MachineState :=
  ps.foldr (fun p g => relocateState p.length g) f

theorem prepend_runs {p : Program} {ps : List Program} {s u f : MachineState} {t r : ℕ}
    (he : execute p t s=some u) (hh : Halted p u)
    (rest : StageRuns ps {u with pc:=0} r f) :
    StageRuns (p::ps) s (t+1+r) (relocateState p.length f) :=
  ⟨t,u,r,f,he,hh,rest,rfl,rfl⟩

theorem shiftedFinal_fields (ps : List Program) (f : MachineState) :
    (shiftedFinal ps f).memory=f.memory ∧
    (shiftedFinal ps f).registers=f.registers ∧
    (shiftedFinal ps f).indices=f.indices := by
  induction ps with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons p ps ih => exact ih

end NLARootSeedStages
end
