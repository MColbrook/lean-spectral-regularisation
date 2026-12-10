module

public import SpectralRegularisation.Implementation.RootBatchScoreWordsWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentLoopCodeWork

@[expose] public section

/-! One charged scalar pass prepares the first score input.  For a
complex pairing w it writes alpha / (re(w)^2 + im(w)^2) at the fresh
even word. The selector only reads these even real words. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Normalize
open DeterministicSpectralRegularisation

def point : Program := [
  .indexMul 130720 130710 130712 1,
  .indexAdd 130721 15 130720 2,.indexAdd 130722 17 130720 3,
  .indexAdd 130723 130722 130711 4,.indexAdd 130724 31 130720 5,
  .read 1 130721 6,.read 2 130722 7,.read 3 130723 8,
  .mul 4 2 2 9,.mul 5 3 3 10,.add 6 4 5 11,.div 1 1 6 12,
  .write 130724 1 13,.halt]

def offset (s : MachineState) := s.indices 130710*s.indices 130712
def alpha (s : MachineState) := s.indices 15+offset s
def pair (s : MachineState) := s.indices 17+offset s
def dst (s : MachineState) := s.indices 31+offset s
def re (s : MachineState) := s.memory (pair s)
def im (s : MachineState) := s.memory (pair s+s.indices 130711)
def den (s : MachineState) := re s*re s+im s*im s

def addressed (s : MachineState) : MachineState :=
  {s with pc:=5, indices:=Function.update (Function.update (Function.update (Function.update
    (Function.update s.indices 130720 (offset s)) 130721 (alpha s)) 130722 (pair s))
    130723 (pair s+s.indices 130711)) 130724 (dst s)}

def ready (s : MachineState) : MachineState :=
  {addressed s with pc:=11, registers:=Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update s.registers 1 (s.memory (alpha s))) 2 (re s)) 3 (im s))
    4 (re s*re s)) 5 (im s*im s)) 6 (den s)}

def doneState (s : MachineState) : MachineState :=
  {ready s with
    pc := 13
    registers := Function.update (ready s).registers 1 (s.memory (alpha s)/den s)
    memory := Function.update s.memory (dst s) (s.memory (alpha s)/den s)}

theorem point_execution (s : MachineState) (pc : s.pc=0) (nz : den s≠0) :
    execute point 13 s=some (doneState s) ∧ Halted point (doneState s) := by
  have a : execute point 5 s=some (addressed s):=by
    simp [execute,step,point,pc,addressed,alpha,pair,dst,offset]
  have b : execute point 6 (addressed s)=some (ready s):=by
    simp [execute,step,point,addressed,ready,re,im,den]
  have c : execute point 2 (ready s)=some (doneState s):=by
    simp [execute,step,point,ready,doneState,addressed,nz]
  constructor
  · rw [show (13:ℕ)=5+6+2 by decide,execute_add,execute_add,a,Option.bind_some,b,Option.bind_some,c]
  · rfl

theorem point_indices (s : MachineState) (i : ℕ) (hi : i<130720 ∨ 130725 ≤ i) :
    (doneState s).indices i=s.indices i := by
  have h0 : i≠130720:=by omega
  have h1 : i≠130721:=by omega
  have h2 : i≠130722:=by omega
  have h3 : i≠130723:=by omega
  have h4 : i≠130724:=by omega
  simp [doneState,ready,addressed,h0,h1,h2,h3,h4]

theorem point_reals (s : MachineState) (i : ℕ) (hi : 7 ≤ i) :
    (doneState s).registers i=s.registers i := by
  have h1 : i≠1:=by omega
  have h2 : i≠2:=by omega
  have h3 : i≠3:=by omega
  have h4 : i≠4:=by omega
  have h5 : i≠5:=by omega
  have h6 : i≠6:=by omega
  simp [doneState,ready,h1,h2,h3,h4,h5,h6]

end NLARootBatch.Normalize
end
