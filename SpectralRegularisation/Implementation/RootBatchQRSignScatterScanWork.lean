module

public import SpectralRegularisation.Implementation.RootBatchQRSignScatterProgressWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode NLARootBatch.Gather

theorem scatter_signed_coordinates {n m : ℕ} (a : MachineState) (pc : a.pc=0) (lab : ℕ→ℕ)
    (valid : SignScatterInput a lab n m) (start : a.indices 179011=0) (amount : a.indices 179001=m)
    (unit : a.indices 179014=1) :
    ∃ t f,execute signScatterScan t a=some f ∧ Halted signScatterScan f ∧
      t≤m*(30+11*Nat.clog 2 (n+1))+1 ∧ f.indices 179011=m ∧ SignScatterProgress a f lab m m:=by
  have init : SignScatterProgress a a lab m 0:=⟨fun _ _ _ _=>rfl,fun _ _ _=>rfl,fun _ _=>rfl,fun _ h=>by omega,fun _ h=>by omega⟩
  have body (j : ℕ) (s : MachineState) (lt : j<m) (_ : s.pc=0) (ix : s.indices 179011=j)
      (ct : s.indices 179001=m) (one : s.indices 179014=1) (cur : SignScatterProgress a s lab m j):=
    sign_scatter_next valid lt ix ct one cur
  obtain ⟨t,f,run,stop,index,_,_,cur,time⟩:=counted_by_cost signScatterScan 179011 179001 179014
    0 1 (signScatterCell.length+1) m (fun j=>j*(30+11*Nat.clog 2 (n+1)))
    (by decide) (by decide) (guard_at ..) (fun j s=>SignScatterProgress a s lab m j) body m 0 a (by omega) pc start amount unit init
  exact ⟨t,f,run,code_halted _ _ _ _ _ stop,by simpa using time,index,⟨cur.indices,cur.reals,cur.frame,cur.realRows,cur.imagRows⟩⟩
end NLARootBatch.Packed
end
