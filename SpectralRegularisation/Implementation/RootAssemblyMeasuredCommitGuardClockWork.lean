module

public import SpectralRegularisation.Implementation.RootBatchCompleteRankMeasuredCommitWork
public import SpectralRegularisation.Implementation.RootBatchSingleRankWorkspaceResetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLARootBatch.Gather NLAFFTClientReferenceCauchyPencilCharpolyValues
open NLARootBatch.Log.Correction NLABalancedRecoveryStageSequence
def measuredCommitExtra:ℕ:=7*(continuingPorts.length+(184207::rankCommitPorts).length)+1+2+10
theorem commit_run_at_measured_time {body:Program}{a b:MachineState}{t:ℕ}
    (run:execute body t {a with pc:=0}=some b)(done:Halted body b):
    ∃f, execute (resetAfterAccepted (commitMeasured body rankCommitPorts)) (t+measuredCommitExtra) {a with pc:=0}=some f ∧
      Halted (resetAfterAccepted (commitMeasured body rankCommitPorts)) f:=by
  have sm:∀i∈(184207::rankCommitPorts),i<220000:=by decide +kernel
  have no:130802∉(184207::rankCommitPorts):=by decide +kernel
  obtain ⟨g,eg,hg,_,_,_⟩:=continuing_guard (a:={a with pc:=0}) rfl run done (184207::rankCommitPorts) sm no
  obtain ⟨er,hr⟩:=rewind_measured_front g
  let c:=relocateState (continuingGuard body (184207::rankCommitPorts)).length (afterRewind g)
  have ex:execute (commitMeasured body rankCommitPorts) (t+7*(continuingPorts.length+(184207::rankCommitPorts).length)+1+2) {a with pc:=0}=some c:=
    execute_sequence _ _ _ _ _ _ _ eg hg er
  have hc:Halted (commitMeasured body rankCommitPorts) c:=halted_sequence _ _ _ hr
  obtain ⟨f,ef,hf,_⟩:=reset_after_accepted_run ex hc
  exact ⟨f,by simpa only [measuredCommitExtra,Nat.add_assoc] using ef,hf⟩
end NLARootBatch.Log.Pack
end
