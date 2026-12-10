module

public import SpectralRegularisation.Implementation.ComplexDiskFilterProgramWork
public import SpectralRegularisation.Implementation.ComplexDiskFilterMemoryWork

@[expose] public section

/-! AI actual row traces for the same fixed25-entry filter. The checked
NLAComplexArgmax.execute_trans model helper is reused with zero new credit. -/
noncomputable section
namespace NLAComplexDiskFilterRows
open DeterministicSpectralRegularisation NLAComplexDiskFilterProgram NLAComplexDiskFilterMemory

def centre (s : MachineState) : ℂ := ⟨s.registers 8,s.registers 9⟩

def loadState (s : MachineState) (z : ℂ) : MachineState :=
  {s with
    pc:=11
    registers:=Function.update (Function.update s.registers 0 z.re) 1 z.im
    indices:=Function.update s.indices 7 (s.indices 5+1)}

def scoreState (s : MachineState) : MachineState :=
  {s with
    pc:=16
    registers:=Function.update (Function.update (Function.update (Function.update
      (Function.update s.registers 2 (s.registers 0-s.registers 8)) 3 (s.registers 1-s.registers 9))
      4 ((s.registers 0-s.registers 8)*(s.registers 0-s.registers 8)))
      5 ((s.registers 1-s.registers 9)*(s.registers 1-s.registers 9)))
      6 ((s.registers 0-s.registers 8)*(s.registers 0-s.registers 8)+
        (s.registers 1-s.registers 9)*(s.registers 1-s.registers 9))}

def testState (s : MachineState) (z : ℂ) : MachineState :=
  {scoreState (loadState s z) with
    pc:=
    if s.registers 7<Complex.normSq (z-centre s) then 22 else 17}

def copyState (s : MachineState) : MachineState :=
  {s with
    pc:=22
    memory:=writePair s.memory (s.indices 6) ⟨s.registers 0,s.registers 1⟩
    indices:=Function.update (Function.update s.indices 6 (s.indices 6+2)) 1 (s.indices 1+1)}

def advanceState (s : MachineState) : MachineState :=
  {s with
    pc:=23
    indices:=Function.update s.indices 5 (s.indices 5+2)}

def rowComplete (s : MachineState) (z : ℂ) : MachineState :=
  if Complex.normSq (z-centre s)≤s.registers 7 then
    advanceState (copyState (testState s z))
  else advanceState (testState s z)

theorem load_execute (s : MachineState) (z : ℂ) (hpc : s.pc=8) (hOne : s.indices 3=1)
    (hRe : s.memory (s.indices 5)=z.re) (hIm : s.memory (s.indices 5+1)=z.im) :
    execute filterProgram 3 s=some (loadState s z) := by
  simp [execute,step,filterProgram,hpc,hOne,hRe,hIm,loadState]

theorem score_execute (s : MachineState) (hpc : s.pc=11) :
    execute filterProgram 5 s=some (scoreState s) := by
  simp [execute,step,filterProgram,hpc,scoreState]

theorem test_execute (s : MachineState) (z : ℂ) (hpc : s.pc=8) (hOne : s.indices 3=1)
    (hRe : s.memory (s.indices 5)=z.re) (hIm : s.memory (s.indices 5+1)=z.im) :
    execute filterProgram 9 s=some (testState s z) := by
  have hl:=load_execute s z hpc hOne hRe hIm
  have hs:=score_execute (loadState s z) rfl
  have hc : execute filterProgram 1 (scoreState (loadState s z))=some (testState s z) := by
    by_cases h : s.registers 7<Complex.normSq (z-centre s)
    · have hp : s.registers 7<(z.re-s.registers 8)*(z.re-s.registers 8)+
          (z.im-s.registers 9)*(z.im-s.registers 9) := by
        simpa [centre,Complex.normSq_apply] using h
      simp [execute,step,filterProgram,testState,h,scoreState,loadState,hp]
    · have hp : ¬s.registers 7<(z.re-s.registers 8)*(z.re-s.registers 8)+
          (z.im-s.registers 9)*(z.im-s.registers 9) := by
        simpa [centre,Complex.normSq_apply] using h
      simp [execute,step,filterProgram,testState,h,scoreState,loadState,hp]
  exact NLAComplexArgmax.execute_trans _ 8 1 s _ _
    (NLAComplexArgmax.execute_trans _ 3 5 s _ _ hl hs) hc

theorem copy_execute (s : MachineState) (hpc : s.pc=17) (hOne : s.indices 3=1) :
    execute filterProgram 5 s=some (copyState s) := by
  simp [execute,step,filterProgram,hpc,hOne,copyState,writePair,Nat.add_assoc,Function.update_idem]

theorem advance_execute (s : MachineState) (hpc : s.pc=22) (hTwo : s.indices 4=2) :
    execute filterProgram 1 s=some (advanceState s) := by
  simp [execute,step,filterProgram,hpc,hTwo,advanceState]

theorem row_execute (s : MachineState) (z : ℂ) (hpc : s.pc=8)
    (hOne : s.indices 3=1) (hTwo : s.indices 4=2)
    (hRe : s.memory (s.indices 5)=z.re) (hIm : s.memory (s.indices 5+1)=z.im) :
    ∃ q : ℕ, execute filterProgram q s=some (rowComplete s z) ∧ q≤15 := by
  have ht:=test_execute s z hpc hOne hRe hIm
  by_cases h : Complex.normSq (z-centre s)≤s.registers 7
  · have hnot : ¬s.registers 7<Complex.normSq (z-centre s) := not_lt_of_ge h
    have hp : (testState s z).pc=17 := by simp [testState,hnot]
    have ho : (testState s z).indices 3=1 := by simp [testState,scoreState,loadState,hOne]
    have hc:=copy_execute (testState s z) hp ho
    have h2 : (copyState (testState s z)).indices 4=2 := by simp [copyState,testState,scoreState,loadState,hTwo]
    have ha:=advance_execute (copyState (testState s z)) rfl h2
    refine ⟨15,?_,le_rfl⟩
    simpa only [rowComplete,ite_eq_left h] using NLAComplexArgmax.execute_trans _ 9 6 s _ _ ht
      (NLAComplexArgmax.execute_trans _ 5 1 _ _ _ hc ha)
  · have hlt : s.registers 7<Complex.normSq (z-centre s) := lt_of_not_ge h
    have hp : (testState s z).pc=22 := by simp [testState,hlt]
    have h2 : (testState s z).indices 4=2 := by simp [testState,scoreState,loadState,hTwo]
    have ha:=advance_execute (testState s z) hp h2
    refine ⟨10,?_,by omega⟩
    simpa only [rowComplete,ite_eq_right h] using NLAComplexArgmax.execute_trans _ 9 1 s _ _ ht ha

theorem rowComplete_pc (s : MachineState) (z : ℂ) : (rowComplete s z).pc=23 := by
  unfold rowComplete; split_ifs <;> rfl

theorem rowComplete_read_pointer (s : MachineState) (z : ℂ) :
    (rowComplete s z).indices 5=s.indices 5+2 := by
  unfold rowComplete; split_ifs <;> simp [advanceState,copyState,testState,scoreState,loadState]

theorem rowComplete_write_pointer (s : MachineState) (z : ℂ) :
    (rowComplete s z).indices 6=s.indices 6+
      if Complex.normSq (z-centre s)≤s.registers 7 then 2 else 0 := by
  unfold rowComplete; split_ifs <;> simp [advanceState,copyState,testState,scoreState,loadState]

theorem rowComplete_count (s : MachineState) (z : ℂ) :
    (rowComplete s z).indices 1=s.indices 1+
      if Complex.normSq (z-centre s)≤s.registers 7 then 1 else 0 := by
  unfold rowComplete; split_ifs <;> simp [advanceState,copyState,testState,scoreState,loadState]

theorem rowComplete_memory (s : MachineState) (z : ℂ) :
    (rowComplete s z).memory=if Complex.normSq (z-centre s)≤s.registers 7 then
      writePair s.memory (s.indices 6) z else s.memory := by
  unfold rowComplete; split_ifs <;> simp [advanceState,copyState,testState,scoreState,loadState]

theorem rowComplete_indices_outside (s : MachineState) (z : ℂ) (r : ℕ)
    (h1 : r≠1) (h5 : r≠5) (h6 : r≠6) (h7 : r≠7) :
    (rowComplete s z).indices r=s.indices r := by
  unfold rowComplete; split_ifs <;>
    simp [advanceState,copyState,testState,scoreState,loadState,Function.update_of_ne h1,
      Function.update_of_ne h5,Function.update_of_ne h6,Function.update_of_ne h7]

theorem rowComplete_threshold (s : MachineState) (z : ℂ) :
    (rowComplete s z).registers 7=s.registers 7 := by
  unfold rowComplete; split_ifs <;> simp [advanceState,copyState,testState,scoreState,loadState]

theorem rowComplete_high_reals (s : MachineState) (z : ℂ) (r : ℕ) (hr : 8≤r) :
    (rowComplete s z).registers r=s.registers r := by
  unfold rowComplete; split_ifs <;> dsimp only [advanceState,copyState,testState,scoreState,loadState]
  all_goals repeat rw [Function.update_of_ne (by omega)]

end NLAComplexDiskFilterRows
end
