module

public import SpectralRegularisation.Implementation.RootPrivateRegisterTraceWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork
public import SpectralRegularisation.Implementation.RootReferenceSavedPointersWork
public import SpectralRegularisation.Implementation.RootFirstIndividualInstalledWork

@[expose] public section

/-! Four ordinary words carry the radius, threshold, allowed bad count and
policy across a fixed consumer. Its original execution is replayed with
the same memory and control flow. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSelectorParameters
open DeterministicSpectralRegularisation NLARootPrivateRegisters NLABalancedRecoveryStageSequence

def saveCode (k : ℕ) : Program :=
  [.copy k 114000 1,.copy (k+1) 114001 2,.indexLiteral k 0 3,
   .indexAdd (k+1) 114004 k 4,.indexAdd (k+2) 107800 k 5,.halt]

def saved (k : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc:=5
    registers:=Function.update (Function.update s.registers k (s.registers 114000)) (k+1) (s.registers 114001),
    indices:=Function.update (Function.update (Function.update s.indices k 0) (k+1) (s.indices 114004)) (k+2) (s.indices 107800)}

def restoreCode (k : ℕ) : Program :=
  [.copy 114000 k 1,.copy 114001 (k+1) 2,.indexAdd 114004 (k+1) k 3,.indexAdd 107800 (k+2) k 4,.halt]

def restored (k : ℕ) (s : MachineState) : MachineState :=
  {s with
   pc:=4
   registers:=Function.update (Function.update s.registers 114000 (s.registers k)) 114001 (s.registers (k+1)),
   indices:=Function.update (Function.update s.indices 114004 (s.indices (k+1)+s.indices k)) 107800 (s.indices (k+2)+s.indices k)}

theorem save_exec (k : ℕ) (hk : 140000<k) (s : MachineState) :
    execute (saveCode k) 5 {s with pc:=0}=some (saved k s) ∧ Halted (saveCode k) (saved k s) := by
  have n1 : (114001:ℕ)≠k:=by omega
  have n2 : (114004:ℕ)≠k:=by omega
  have n3 : (107800:ℕ)≠k:=by omega
  have n4 : (107800:ℕ)≠k+1:=by omega
  simp [saveCode,saved,Halted,execute,step,Function.update_apply,n1,n2,n3,n4]

theorem restore_exec (k : ℕ) (hk : 140000<k) (s : MachineState) :
    execute (restoreCode k) 4 {s with pc:=0}=some (restored k s) ∧ Halted (restoreCode k) (restored k s) := by
  have n1 : k+1≠114000:=by omega
  have n2 : k+2≠114004:=by omega
  have n3 : k≠114004:=by omega
  simp [restoreCode,restored,Halted,execute,step,Function.update_apply,n1,n2,n3]

theorem saved_reals (k i : ℕ) (s : MachineState) (hi : i<k) : (saved k s).registers i=s.registers i := by
  simp [saved,Function.update_apply,show i≠k by omega,show i≠k+1 by omega]

theorem saved_indices (k i : ℕ) (s : MachineState) (hi : i<k) : (saved k s).indices i=s.indices i := by
  simp [saved,Function.update_apply,show i≠k by omega,show i≠k+1 by omega,show i≠k+2 by omega]

theorem start_overlay (p : Program) (s : MachineState) :
    overlay (bound p) (saved (bound p) s) {s with pc:=0} = {saved (bound p) s with pc:=0} := by
  have hr : merge (bound p) s.registers (saved (bound p) s).registers=(saved (bound p) s).registers:=by
    funext j;by_cases hj:j<bound p
    · simp [merge,hj,saved_reals _ _ _ hj]
    · simp [merge,hj]
  have hi : merge (bound p) s.indices (saved (bound p) s).indices=(saved (bound p) s).indices:=by
    funext j;by_cases hj:j<bound p
    · simp [merge,hj,saved_indices _ _ _ hj]
    · simp [merge,hj]
  simp only [overlay,hr,hi];rfl

def guarded (p : Program) := sequenceProgram (sequenceProgram (saveCode (bound p)) p) (restoreCode (bound p))

theorem guarded_run (p : Program) (s b : MachineState) (t : ℕ)
    (ex : execute p t {s with pc:=0}=some b) (hh : Halted p b) :
    ∃ f,execute (guarded p) (5+1+t+1+4) {s with pc:=0}=some f ∧ Halted (guarded p) f ∧
      f.memory=b.memory ∧ f.registers 114000=s.registers 114000 ∧ f.registers 114001=s.registers 114001 ∧
      f.indices 114004=s.indices 114004 ∧ f.indices 107800=s.indices 107800 ∧
      ∀ i≤140000,i≠114004 → i≠107800 → f.indices i=b.indices i := by
  let k:=bound p
  have hk : 140000<k:=by unfold k bound;omega
  let a:=saved k s
  let c:=overlay k a b
  have e:=execute_overlay p t {s with pc:=0} a
  rw [ex,Option.map_some,start_overlay] at e
  have hc : Halted p c:=hh
  obtain ⟨es,hs⟩:=save_exec k hk s
  have one:=execute_sequence _ _ _ _ _ _ _ es hs e
  have oneH:=halted_sequence (saveCode k) p c hc
  let mid:=relocateState (saveCode k).length c
  obtain ⟨er,hr⟩:=restore_exec k hk mid
  have two:=execute_sequence _ _ _ _ _ _ _ one oneH er
  have twoH:=halted_sequence (sequenceProgram (saveCode k) p) (restoreCode k) _ hr
  refine ⟨_,two,twoH,rfl,?_,?_,?_,?_,?_⟩
  · simp [relocateState,restored,mid,c,overlay,merge,a,saved,Function.update_apply]
  · simp [relocateState,restored,mid,c,overlay,merge,a,saved,Function.update_apply]
  · simp [relocateState,restored,mid,c,overlay,merge,a,saved,Function.update_apply]
  · simp [relocateState,restored,mid,c,overlay,merge,a,saved,Function.update_apply]
  · intro i hi h1 h2
    have low : i<k:=by omega
    simp [relocateState,restored,mid,c,overlay,merge,Function.update_apply,low,h1,h2]

end NLARootSelectorParameters
end
