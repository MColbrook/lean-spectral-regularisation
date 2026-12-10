module

/- Executed metadata and scalar setup for the precision routine. -/
public import SpectralRegularisation.Implementation.RootPrecisionProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootPrecisionSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootPrecisionProgram

def prepared (b : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  returned b (run args {s with pc:=0})

structure Cache (m d scale b : ℕ) (s : MachineState) : Prop where
  degree : s.indices 4400=m
  childDegree : s.indices 4404=d
  dilation : s.indices 4405=scale
  precision : s.indices 4500=b
  paperB : s.indices 197=precisionB m b
  powerExponent : s.indices 4502=precisionB m b+3
  one : s.indices 4506=1
  zero : s.indices 4509=0

theorem setup_call (b : ℕ) (args : List Assignment) (hb : b<7)
    (hBlock : block b=call b (program args)) (s : MachineState) (hpc : s.pc=address b) :
    execute precisionProgram (args.length+1) s=some (prepared b args s) := by
  obtain ⟨he,hh,hp⟩ := program_correct args {s with pc:=0} rfl
  exact execute_call b (program args) hb hBlock s _ hpc args.length he hh

theorem prepared_memory (b : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared b args s).memory=s.memory := run_memory args {s with pc:=0}

theorem prepared_registers (b : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared b args s).registers=s.registers := run_reals args {s with pc:=0}

theorem prepared_index (b : ℕ) (args : List Assignment) (s : MachineState) (i : ℕ)
    (hOut : ∀ a∈args,i≠destination a) : (prepared b args s).indices i=s.indices i :=
  run_index_outside args {s with pc:=0} i hOut

theorem Cache.transfer (m d scale b : ℕ) {s t : MachineState} (h : Cache m d scale b s)
    (hFrame : ∀ i, 197 ≤ i → t.indices i=s.indices i) : Cache m d scale b t :=
  ⟨(hFrame _ (by decide)).trans h.degree,(hFrame _ (by decide)).trans h.childDegree,
   (hFrame _ (by decide)).trans h.dilation,(hFrame _ (by decide)).trans h.precision,
   (hFrame _ (by decide)).trans h.paperB,(hFrame _ (by decide)).trans h.powerExponent,
   (hFrame _ (by decide)).trans h.one,(hFrame _ (by decide)).trans h.zero⟩

theorem initial_values (m d scale b : ℕ) (s : MachineState)
    (hM : s.indices 4400=m) (hD : s.indices 4404=d) (hS : s.indices 4405=scale) (hB : s.indices 4500=b) :
    Cache m d scale b (prepared 0 initialAssignments s) ∧
      (prepared 0 initialAssignments s).indices 105=ceilInput d scale := by
  constructor
  · constructor <;> simp [prepared,returned,initialAssignments,run,applyAssignment,value,destination,
      hM,hD,hS,hB,precisionB,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  · simp [prepared,returned,initialAssignments,run,applyAssignment,value,destination,
      hD,hS,ceilInput,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem final_values (m d scale b k : ℕ) (s : MachineState) (h : Cache m d scale b s)
    (hLog : s.indices 100=k) :
    (prepared 5 finalAssignments s).indices 197=precisionB m b ∧
      (prepared 5 finalAssignments s).indices 4501=d*(precisionB m b+k+1) ∧
      (prepared 5 finalAssignments s).indices 0=d+1 ∧
      (prepared 5 finalAssignments s).indices 1=d ∧
      (prepared 5 finalAssignments s).indices 4405=scale := by
  simp [prepared,returned,finalAssignments,run,applyAssignment,value,destination,
    h.paperB,h.childDegree,h.one,h.zero,h.dilation,hLog,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

def powerReady (s : MachineState) : MachineState :=
  {s with pc:=address 2,registers:=Function.update (Function.update s.registers 0 (s.indices 4502:ℝ)) 5 (1/2)}

theorem power_input_call (s : MachineState) (hpc : s.pc=address 1) :
    execute precisionProgram 3 s=some (powerReady s) := by
  let result : MachineState := {s with
    pc:=2
    registers:=Function.update (Function.update s.registers 0 (s.indices 4502:ℝ)) 5 (1/2)}
  have he : execute powerInputProgram 2 {s with pc:=0}=some result := by
    simp [execute,step,powerInputProgram,result]
  exact execute_call 1 powerInputProgram (by decide) rfl s result hpc 2 he rfl

def saved (s : MachineState) : MachineState :=
  {s with pc:=address 4,registers:=Function.update s.registers 250 (s.registers 4)}

theorem save_eta_call (s : MachineState) (hpc : s.pc=address 3) :
    execute precisionProgram 2 s=some (saved s) := by
  let result : MachineState := {s with pc:=1,registers:=Function.update s.registers 250 (s.registers 4)}
  have he : execute saveEtaProgram 1 {s with pc:=0}=some result := by
    simp [execute,step,saveEtaProgram,result]
  exact execute_call 3 saveEtaProgram (by decide) rfl s result hpc 1 he rfl

def fieldResult (s : MachineState) : MachineState :=
  {s with pc:=address 7,registers:=
    Function.update (Function.update (Function.update (Function.update s.registers 7
      ((s.indices 4405:ℝ)*100)) 8 100) 251 (s.registers 250/((s.indices 4405:ℝ)*100))) 0 (s.registers 250)}

theorem final_field_call (s : MachineState) (hpc : s.pc=address 6) (hScale : s.indices 4405 ≠ 0) :
    execute precisionProgram 6 s=some (fieldResult s) := by
  let result : MachineState := {fieldResult s with pc:=5}
  have he : execute finalFieldProgram 5 {s with pc:=0}=some result := by
    simp [execute,step,finalFieldProgram,result,fieldResult,hScale]
    funext i
    by_cases h7 : i=7 <;> simp_all [Function.update_apply]
  exact execute_call 6 finalFieldProgram (by decide) rfl s result hpc 5 he rfl

end NLARootPrecisionSetup
end
