module

public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

/-! Finite proof-local sequence relation. No component trace is a raw-entry
premise: whole-entry clients construct this relation from executed components. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedStages
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def stagesProgram : List Program → Program
  | [] => [.halt]
  | p::ps => sequenceProgram p (stagesProgram ps)

def StageRuns : List Program → MachineState → ℕ → MachineState → Prop
  | [],s,t,f => t=0 ∧ f=s ∧ s.pc=0
  | p::ps,s,t,f => ∃t1 u tr g,
      execute p t1 s=some u ∧ Halted p u ∧
      StageRuns ps {u with pc:=0} tr g ∧ t=t1+1+tr ∧ f=relocateState p.length g

theorem stages_execute {ps : List Program} {s f : MachineState} {t : ℕ}
    (h : StageRuns ps s t f) : execute (stagesProgram ps) t s=some f := by
  induction ps generalizing s f t with
  | nil =>
    obtain ⟨rfl,rfl,hpc⟩:=h
    rfl
  | cons p ps ih =>
    obtain ⟨t1,u,tr,g,he,hh,hrest,rfl,rfl⟩:=h
    exact execute_sequence p (stagesProgram ps) s u g t1 tr he hh (ih hrest)

theorem stages_halted {ps : List Program} {s f : MachineState} {t : ℕ}
    (h : StageRuns ps s t f) : Halted (stagesProgram ps) f := by
  induction ps generalizing s f t with
  | nil =>
    obtain ⟨rfl,rfl,hpc⟩:=h
    simp [Halted,stagesProgram,hpc]
  | cons p ps ih =>
    obtain ⟨t1,u,tr,g,he,hh,hrest,rfl,rfl⟩:=h
    exact halted_sequence p (stagesProgram ps) g (ih hrest)

end NLARootSeedStages
end
