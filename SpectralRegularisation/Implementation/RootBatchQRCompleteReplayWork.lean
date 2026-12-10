module

public import SpectralRegularisation.Implementation.RootBatchQRReplayPrefixCompilerWork
public import SpectralRegularisation.Implementation.RootBatchQRReplayPrefixStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARootBatch.ReplayLoop

def qrReplayPrefix:=columnLoop qrReplayColumn

theorem replay_qr_prefix {N b B m : ℕ} (a : MachineState) (pc : a.pc=0) (mat : Bool→Bool→ℕ→ℕ→ℝ)
    (limit : a.indices 178170=m) (initial : ∀ adj,QRTableSource a adj N 0 b (mat adj))
    (place : QRPlanePlacement a N B) (inputs : QRReplayInputs a N m B mat) :
    ∃ t f,execute qrReplayPrefix t a=some f ∧ Halted qrReplayPrefix f ∧
      t≤m*(qrReplayCost N b+2)+1 ∧ QRReplayState a f N m b B mat:=by
  have start : QRReplayState a a N 0 b B mat:=⟨initial,place,by simp,fun _ _ _=>rfl,rfl,rfl,rfl,fun _ _=>rfl⟩
  let I:=fun j s=>QRReplayState a s N j b B mat
  let C:=fun j=>j*(qrReplayCost N b+2)
  have ports (j : ℕ) (s : MachineState) (cur : I j s) : s.indices 178101=j ∧ s.indices 178170=m:=
    ⟨(cur.bank false).rank,(cur.high _ (by decide)).trans limit⟩
  have next (j : ℕ) (s : MachineState) (lt : j<m) (cur : I j s) (p : s.pc=0) :
      ∃ t f,execute qrReplayColumn t s=some f ∧ Halted qrReplayColumn f ∧ I (j+1) {f with pc:=0} ∧ C j+t+2≤C (j+1):=by
    obtain ⟨t,f,go,hh,ct,order⟩:=qr_replay_prefix_step inputs cur lt p
    exact ⟨t,f,go,hh,order,by dsimp [C];rw [Nat.succ_mul];omega⟩
  obtain ⟨t,z,go,hh,last,cost⟩:=run_column_loop qrReplayColumn m I C ports next m 0 a (by omega) pc start
  refine ⟨t,_,go,hh,by simpa [C] using cost,?_⟩
  exact ⟨fun adj=>⟨(last.bank adj).dim,(last.bank adj).rank,(last.bank adj).small,(last.bank adj).positive,
    (last.bank adj).budget,(last.bank adj).bits,(last.bank adj).mesh,(last.bank adj).shift,(last.bank adj).radix,
    (last.bank adj).power,(last.bank adj).entries,(last.bank adj).cols,(last.bank adj).biases,(last.bank adj).stored⟩,
    ⟨last.placement.pointers,last.placement.room⟩,last.frontier,last.before,last.qbase,last.rbase,last.bits,last.high⟩
end NLARootBatch.Packed
end
