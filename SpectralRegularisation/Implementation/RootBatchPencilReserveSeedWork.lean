module

public import SpectralRegularisation.Implementation.RootBatchPencilSeedFromStarterWork
public import SpectralRegularisation.Implementation.RootBatchPendingReserveWork

@[expose] public section

/-! All pending slots are reserved after the starter and before the
subsequent coordinate tables. The paper's precomputed length is read
from the actual capacity register. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log

def restoreDim : List Assignment := [.literal 131210 0,.add 0 131200 131210]
def reserveAfterSeed := sequenceProgram (program restoreDim) (program reserveAssignments)
def seedAndRoom := sequenceProgram seedBankCode reserveAfterSeed

theorem seed_capacity_frame {a f : MachineState} {t : ℕ} (e : execute seedBankCode t a=some f) :
    f.indices 107710=a.indices 107710:=
  execute_keeps_index seedBankCode 107710 t a f (by unfold programKeepsIndex;decide) e

theorem reserve_pending {n b : ℕ} (a : MachineState) (pc : a.pc=0) (dim : a.indices 131200=n)
    (base : a.indices 131202=b) (ptr : a.indices 31=recordBase n b 1) :
    ∃ f,execute reserveAfterSeed 13 a=some f ∧ Halted reserveAfterSeed f ∧
      f.indices 131200=n ∧ f.indices 131202=b ∧ f.indices 130800=n ∧ f.indices 130801=recordBase n b 1 ∧
      f.indices 130802=0 ∧ f.indices 107710=a.indices 107710 ∧
      f.indices 31=recordBase n b (a.indices 107710+1) ∧ f.memory=a.memory ∧
      (∀ j,j<a.indices 107710 → recordBase n (recordBase n b 1) j+6*n+2≤f.indices 31) := by
  let m:=run restoreDim a
  let d:={m with pc:=0}
  have first:=program_correct restoreDim a pc
  have dm : d.memory=a.memory:=run_memory _ _
  have input : d.indices 0=n ∧ d.indices 31=recordBase n b 1 ∧ d.indices 107710=a.indices 107710 ∧
      d.indices 131200=n ∧ d.indices 131202=b:=by
    simp [d,m,restoreDim,run,applyAssignment,destination,value,Function.update,dim,base,ptr]
  obtain ⟨n0,tp,cap,hn,hb⟩:=input
  obtain ⟨f,ex,hf,fn,fb,fc,endPtr,fm,fr,room,keep⟩:=reserve_records d rfl
  have all:=execute_sequence _ _ a m f 2 10 first.1 first.2.1 ex
  have endF : f.indices 31=recordBase n b (a.indices 107710+1):=by
    rw [endPtr,n0,tp,cap,record_shift]
  refine ⟨_,all,halted_sequence _ _ _ hf,(keep _ (by decide) (by decide)).trans hn,
    (keep _ (by decide) (by decide)).trans hb,fn.trans n0,fb.trans tp,fc,
    (keep _ (by decide) (by decide)).trans cap,endF,fm.trans dm,?_⟩
  intro j hj
  simpa only [relocateState,tp,n0] using room j (cap ▸ hj)

end NLARootBatch.Log.Pack
end
