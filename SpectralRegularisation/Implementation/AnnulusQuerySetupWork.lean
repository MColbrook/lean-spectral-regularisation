module

/- Executed argument preparation for the coefficient-to-annulus query. -/
public import SpectralRegularisation.Implementation.AnnulusQueryProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusQuerySetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAAnnulusQueryProgram

def prepared (radix b : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  returned radix b (run args {s with pc:=0})

structure Cache (m source arena B left right : ℕ) (s : MachineState) : Prop where
  degree : s.indices 4600=m
  sourceBase : s.indices 4601=source
  arenaBase : s.indices 4602=arena
  precision : s.indices 4603=B
  powerExponent : s.indices 4604=B+3
  leftBase : s.indices 4605=left
  rightBase : s.indices 4606=right
  zero : s.indices 4609=0

theorem setup_call (radix b : ℕ) (args : List Assignment) (hb : b<8)
    (hBlock : block radix b=call radix b (program args)) (s : MachineState)
    (hpc : s.pc=address radix b) :
    execute (annulusQueryProgram radix) (args.length+1) s=some (prepared radix b args s) := by
  obtain ⟨he,hh,hp⟩ := program_correct args {s with pc:=0} rfl
  exact execute_call radix b (program args) hb hBlock s _ hpc args.length he hh

theorem prepared_memory (radix b : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared radix b args s).memory=s.memory := run_memory args {s with pc:=0}

theorem prepared_registers (radix b : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared radix b args s).registers=s.registers := run_reals args {s with pc:=0}

theorem prepared_index (radix b : ℕ) (args : List Assignment) (s : MachineState) (i : ℕ)
    (hOut : ∀ a∈args,i≠destination a) :
    (prepared radix b args s).indices i=s.indices i :=
  run_index_outside args {s with pc:=0} i hOut

theorem Cache.transfer (m source arena B left right : ℕ) {s t : MachineState}
    (h : Cache m source arena B left right s)
    (hFrame : ∀ i, 4600 ≤ i → t.indices i=s.indices i) :
    Cache m source arena B left right t :=
  ⟨(hFrame _ (by decide)).trans h.degree,(hFrame _ (by decide)).trans h.sourceBase,
   (hFrame _ (by decide)).trans h.arenaBase,(hFrame _ (by decide)).trans h.precision,
   (hFrame _ (by decide)).trans h.powerExponent,(hFrame _ (by decide)).trans h.leftBase,
   (hFrame _ (by decide)).trans h.rightBase,(hFrame _ (by decide)).trans h.zero⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem start_values (radix m source arena B left right : ℕ) (s : MachineState)
    (hCount : s.indices 0=m+1) (hSource : s.indices 15=source)
    (hArena : s.indices 17=arena) (hB : s.indices 197=B)
    (hLeft : s.indices 3518=left) (hRight : s.indices 3519=right) :
    Cache m source arena B left right (prepared radix 1 startAssignments s) := by
  constructor <;> simp [prepared,returned,startAssignments,run,applyAssignment,value,destination,
    hCount,hSource,hArena,hB,hLeft,hRight]

theorem scan_values (radix m source arena B left right : ℕ) (s : MachineState)
    (h : Cache m source arena B left right s) :
    (prepared radix 4 scanAssignments s).indices 0=m ∧
      (prepared radix 4 scanAssignments s).indices 15=left ∧
      (prepared radix 4 scanAssignments s).indices 16=right ∧
      Cache m source arena B left right (prepared radix 4 scanAssignments s) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [prepared,returned,scanAssignments,run,applyAssignment,value,destination,h.degree,h.zero]
  · simp [prepared,returned,scanAssignments,run,applyAssignment,value,destination,h.leftBase,h.zero]
  · simp [prepared,returned,scanAssignments,run,applyAssignment,value,destination,h.rightBase,h.zero]
  · apply Cache.transfer m source arena B left right h
    intro i hi
    apply prepared_index
    simp [scanAssignments,destination]
    omega

def powerReady (radix : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc:=address radix 3
    registers:=Function.update (Function.update (Function.update (Function.update s.registers
      4600 (s.registers 0)) 4601 (s.registers 1)) 0 (s.indices 4604:ℝ)) 5 (1/2)}

theorem power_input_call (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 2) :
    execute (annulusQueryProgram radix) 5 s=some (powerReady radix s) := by
  let result : MachineState := {powerReady radix s with pc:=4}
  have he : execute powerInputProgram 4 {s with pc:=0}=some result := by
    simp [execute,step,powerInputProgram,result,powerReady]
  exact execute_call radix 2 powerInputProgram (by decide) rfl s result hpc 4 he rfl

theorem powerReady_frames (radix : ℕ) (s : MachineState) :
    (powerReady radix s).memory=s.memory ∧ (powerReady radix s).indices=s.indices ∧
      (∀ i, 252 ≤ i → i≠4600 → i≠4601 → (powerReady radix s).registers i=s.registers i) := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi h0 h1
  simp [powerReady,Function.update_of_ne h0,Function.update_of_ne h1,
    Function.update_of_ne (by omega : i≠0),Function.update_of_ne (by omega : i≠5)]

def etaReady (radix : ℕ) (s : MachineState) : MachineState :=
  {s with pc:=address radix 6,registers:=Function.update s.registers 0 (s.registers 4)}

theorem eta_call (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 5) :
    execute (annulusQueryProgram radix) 2 s=some (etaReady radix s) := by
  let result : MachineState := {etaReady radix s with pc:=1}
  have he : execute etaProgram 1 {s with pc:=0}=some result := by
    simp [execute,step,etaProgram,result,etaReady]
  exact execute_call radix 5 etaProgram (by decide) rfl s result hpc 1 he rfl

end NLAAnnulusQuerySetup
end
