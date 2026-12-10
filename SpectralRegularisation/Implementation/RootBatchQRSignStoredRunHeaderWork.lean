module

public import SpectralRegularisation.Implementation.RootBatchQRSignObservedCacheGroupWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedDirectoryFiveFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 12000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.ReferenceTransport
  NLARootBatch.OccupiedGroups NLARootBatch.PrecisionGroups

def signMoveDirectory : List Assignment:=[.literal 179040 0,.add 179000 180000 179040,.add 179001 133022 179040,
  .add 179010 133024 179040,.add 178103 132702 179040,.add 179012 114352 179040,.add 179051 181220 179040]
def signLoadRun:=sequenceProgram loadGroupDirectory (program signMoveDirectory)
def signLoadPrice {n : ℕ} (levels : Fin n→ℕ) (g : Fin (groupCount levels)):=118+11*(Nat.clog 2 (runStart levels g+1)+Nat.clog 2 (groupSize levels g+1)+
  Nat.clog 2 (2^groupLevel levels g+1)+Nat.clog 2 (height levels g+1)+Nat.clog 2 (groupLevel levels g+1))
theorem sign_run_from_directory {n : ℕ} (level : Fin n→ℕ) (g : Fin (groupCount level)) (a : MachineState) (pc : a.pc=0)
    (rank : a.indices 181220=g.val) (dimension : a.indices 180000=n) (record : StoredRun level (a.indices 180013) g a.memory) :
    ∃ t f,execute signLoadRun t a=some f ∧ Halted signLoadRun f ∧ t≤signLoadPrice level g ∧
      f.indices 179000=n ∧ f.indices 179001=groupSize level g ∧ f.indices 179010=runStart level g ∧
      f.indices 178103=2^groupLevel level g ∧ f.indices 179012=a.indices 114352 ∧ f.indices 179051=g.val ∧
      f.memory=a.memory ∧ f.indices 31=a.indices 31 ∧
      (∀ k,k∈[114003,114352,120002,120003,120004,179007,179008,179013,179050,180000,180012,180013,181220] → f.indices k=a.indices k):=by
  obtain ⟨u,s,ex,hh,_,start,m,bit,_,_,mem,ix,re,ct⟩:=read_occupied_directory level g a pc rank record
  let c:={s with pc:=0}
  obtain ⟨go,hg,_⟩:=NLANaturalIndexCode.program_correct signMoveDirectory c rfl
  let f:=run signMoveDirectory c
  have ds : c.indices 180000=n:=(ix _ (by decide) (by decide)).trans dimension
  have sz : c.indices 133022=groupSize level g:=m
  have low : c.indices 133024=runStart level g:=start
  have b : c.indices 132702=2^groupLevel level g:=bit
  have st : c.indices 114352=a.indices 114352:=ix _ (by decide) (by decide)
  have rk : c.indices 181220=g.val:=(ix _ (by decide) (by decide)).trans rank
  have len : signMoveDirectory.length=7:=rfl
  have clock:=execute_sequence _ _ _ _ _ _ _ ex hh go
  rw [len] at clock
  have vals : f.indices 179000=n ∧ f.indices 179001=groupSize level g ∧ f.indices 179010=runStart level g ∧
      f.indices 178103=2^groupLevel level g ∧ f.indices 179012=a.indices 114352 ∧ f.indices 179051=g.val:=by
    simp [f,signMoveDirectory,run,applyAssignment,destination,value,ds,sz,low,b,st,rk]
  refine ⟨_,_,clock,halted_sequence _ _ _ hg,by unfold signLoadPrice;omega,vals.1,vals.2.1,vals.2.2.1,vals.2.2.2.1,vals.2.2.2.2.1,
    vals.2.2.2.2.2,(run_memory signMoveDirectory c).trans mem,?_,?_⟩
  · change f.indices 31=_;have fc : c.indices 31=a.indices 31:=ix _ (by decide) (by decide);simp [f,signMoveDirectory,run,applyAssignment,destination,fc]
  · intro k hk;change f.indices k=_
    have cc : c.indices k=a.indices k:=ix k (by simp at hk;omega) (by simp at hk ⊢;omega)
    simp only [f,signMoveDirectory,run,applyAssignment,destination];repeat rw [Function.update_of_ne (by simp at hk;omega)]
    exact cc
end NLARootBatch.Packed
end
