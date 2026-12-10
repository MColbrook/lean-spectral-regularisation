module

public import SpectralRegularisation.Implementation.VectorComponentMaxProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorComponentMaxEffects
open DeterministicSpectralRegularisation NLAVectorComponentMax NLAVectorComponentMaxProgram

def roundState (s : MachineState) : MachineState := advanceState (imState (reState s))

theorem re_values (s : MachineState) (hs : s.registers 71=(s.registers 70)^2) :
    (reState s).registers 70=select (s.registers 70) (s.memory (s.indices 59501)) ∧
      (reState s).registers 71=((reState s).registers 70)^2 := by
  by_cases h : (s.registers 70)^2<(s.memory (s.indices 59501))^2
  · simp [reState,select,hs,h]
  · simp [reState,select,hs,h]

theorem im_values (s : MachineState) (hs : s.registers 71=(s.registers 70)^2) :
    (imState s).registers 70=select (s.registers 70) (s.memory (s.indices 59501+1)) ∧
      (imState s).registers 71=((imState s).registers 70)^2 := by
  by_cases h : (s.registers 70)^2<(s.memory (s.indices 59501+1))^2
  · simp [imState,select,hs,h]
  · simp [imState,select,hs,h]

theorem re_registers (s : MachineState) (i : ℕ)
    (h70 : i≠70) (h71 : i≠71) (h72 : i≠72) (h73 : i≠73) :
    (reState s).registers i=s.registers i := by
  by_cases h : s.registers 71<(s.memory (s.indices 59501))^2
  all_goals simp [reState,h,h70,h71,h72,h73]

theorem im_registers (s : MachineState) (i : ℕ)
    (h70 : i≠70) (h71 : i≠71) (h74 : i≠74) (h75 : i≠75) :
    (imState s).registers i=s.registers i := by
  by_cases h : s.registers 71<(s.memory (s.indices 59501+1))^2
  all_goals simp [imState,h,h70,h71,h74,h75]

theorem round_values (s : MachineState) (hs : s.registers 71=(s.registers 70)^2) :
    (roundState s).registers 70=select (select (s.registers 70)
      (s.memory (s.indices 59501))) (s.memory (s.indices 59501+1)) ∧
      (roundState s).registers 71=((roundState s).registers 70)^2 := by
  have hr:=re_values s hs
  have hi:=im_values (reState s) hr.2
  refine ⟨?_,hi.2⟩
  change (imState (reState s)).registers 70=_
  rw [hi.1,hr.1]
  rfl

theorem round_memory (s : MachineState) : (roundState s).memory=s.memory := rfl

theorem round_index (s : MachineState) (i : ℕ)
    (h0 : i≠59500) (h1 : i≠59501) (h3 : i≠59503) :
    (roundState s).indices i=s.indices i := by
  simp [roundState,advanceState,imState,reState,h0,h1,h3]

theorem round_counter (s : MachineState) :
    (roundState s).indices 59500=s.indices 59500+1 := by
  simp [roundState,advanceState,imState,reState]

theorem round_cursor (s : MachineState) :
    (roundState s).indices 59501=s.indices 59501+s.indices 59502 := by
  simp [roundState,advanceState,imState,reState]

theorem round_registers (s : MachineState) (i : ℕ)
    (h70 : i≠70) (h71 : i≠71) (h72 : i≠72) (h73 : i≠73) (h74 : i≠74) (h75 : i≠75) :
    (roundState s).registers i=s.registers i := by
  exact (im_registers (reState s) i h70 h71 h74 h75).trans
    (re_registers s i h70 h71 h72 h73)

theorem round_execution (s : MachineState) (hp : s.pc=8)
    (hguard : s.indices 59500<s.indices 59000) (hone : s.indices 59504=1) :
    ∃t,execute maxProgram t s=some (roundState s) ∧ t ≤ 14 := by
  have hg:=guard_execution s hp hguard
  obtain ⟨tr,hr,htr⟩:=re_execution {s with pc:=9} rfl
  change execute maxProgram tr {s with pc:=9}=some (reState s) at hr
  obtain ⟨ti,hi,hti⟩:=im_execution (reState s) rfl hone
  have ha:=advance_execution (imState (reState s)) rfl
    (show (imState (reState s)).indices 59504=1 by simpa [imState,reState] using hone)
  have h1:=NLAScalarTrialSelector.execute_trans maxProgram 1 tr s _ _ hg hr
  have h2:=NLAScalarTrialSelector.execute_trans maxProgram (1+tr) ti s _ _ h1 hi
  have h3:=NLAScalarTrialSelector.execute_trans maxProgram (1+tr+ti) 2 s _ _ h2 ha
  exact ⟨1+tr+ti+2,h3,by omega⟩

end NLAVectorComponentMaxEffects
