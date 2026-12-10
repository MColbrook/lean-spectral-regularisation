module

public import SpectralRegularisation.Implementation.RootAssemblyActualTrialCoreWork
public import SpectralRegularisation.Implementation.RootAssemblyActualTrialAdjointWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentIndexSetFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 45000
set_option maxHeartbeats 6000000
namespace NLARootBatch.ActualTrial
open DeterministicSpectralRegularisation NLARealRegisterFrames NLARootBatch.MomentConstruction
def guardedTrialIndex (k:ℕ) : Bool := decide (90000≤k ∧ (k < 116060 ∨ 116092 < k) ∧ (k < 119000 ∨ 120000≤k) ∧
    (k < 184100 ∨ 184209 < k) ∧ (k < 193000 ∨ 193036 < k))
def coreRealPrivate (d:Option ℕ) : Bool := match d with
  | none => true
  | some k => decide (k < 90000)
theorem original_trial_frames (side:Bool) {s f:MachineState} {t:ℕ}
    (ex:execute (if side then sourceAdjointProgram else coreProgram) t s=some f) :
    (∀ i,guardedTrialIndex i=true → f.indices i=s.indices i) ∧
    (∀ (i : ℕ), 90000 ≤ i →  f.registers i=s.registers i) := by
  let code:=if side then sourceAdjointProgram else coreProgram
  have nst:avoidsIndexSet code guardedTrialIndex:=by cases side <;>unfold avoidsIndexSet <;>decide +kernel
  have rst:code.all (fun I=>coreRealPrivate (registerDestination I))=true:=by cases side <;> decide +kernel
  constructor
  · intro i hi;exact index_set_frame code guardedTrialIndex nst ex hi
  · intro i hi
    apply execute_keeps_real code _ _ _ _ _ ex
    apply List.all_eq_true.mpr
    intro I mem
    have ok:=(List.all_eq_true.mp rst) I mem
    apply decide_eq_true
    intro h;rw [h] at ok
    simp [coreRealPrivate] at ok
    omega
end NLARootBatch.ActualTrial
end
