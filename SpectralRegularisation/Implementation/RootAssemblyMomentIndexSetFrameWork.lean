module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheBlockFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARealRegisterFrames

def avoidsIndexSet (code:Program) (member:ℕ→Bool):Prop:=code.all (fun z => match z.indexDestination with
  | none => true
  | some k => !(member k)) = true

theorem index_set_frame (code:Program) (member:ℕ→Bool) {s f:MachineState} {t:ℕ}
    (ok:avoidsIndexSet code member) (run:execute code t s=some f) {i:ℕ} (yes:member i=true):
    f.indices i=s.indices i:=by
  apply execute_keeps_index _ _ _ _ _ _ run
  apply List.all_eq_true.mpr
  intro a inCode
  have safe:=(List.all_eq_true.mp ok) a inCode
  apply decide_eq_true
  intro hit
  simp [hit,yes] at safe
end NLARootBatch.MomentConstruction
end
