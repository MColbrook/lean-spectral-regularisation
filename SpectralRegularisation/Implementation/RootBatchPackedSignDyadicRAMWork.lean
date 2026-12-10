module

public import SpectralRegularisation.Implementation.RootBatchGatherSignsWork

@[expose] public section

/-! The previously proved dyadic digit selector is callable in arbitrary
RAM. Its three natural scratch registers and five real scratch registers
are the only cells it can change. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

structure DyadicFrame (a f : MachineState) : Prop where
  memory : f.memory=a.memory
  indices : ∀ i, 3 ≤ i → f.indices i=a.indices i
  registers : ∀ i, 5 ≤ i → f.registers i=a.registers i

theorem DyadicFrame.trans {a b c : MachineState} (h : DyadicFrame a b) (g : DyadicFrame b c) : DyadicFrame a c :=
  ⟨g.memory.trans h.memory,fun i hi=>(g.indices i hi).trans (h.indices i hi),
    fun i hi=>(g.registers i hi).trans (h.registers i hi)⟩

theorem low_frame (s : MachineState) (k : ℕ) : DyadicFrame s (dyadicRoundLow s k) := by
  refine ⟨rfl,?_,?_⟩
  · intro i hi;simp [dyadicRoundLow,show i≠0 by omega]
  · intro i hi;simp [dyadicRoundLow,show i≠3 by omega,show i≠1 by omega]

theorem high_frame (s : MachineState) (k : ℕ) : DyadicFrame s (dyadicRoundHigh s k) := by
  refine ⟨rfl,?_,?_⟩
  · intro i hi;simp [dyadicRoundHigh,show i≠0 by omega]
  · intro i hi;simp [dyadicRoundHigh,show i≠3 by omega,show i≠1 by omega,show i≠0 by omega,show i≠2 by omega]

theorem loop_frame (k : ℕ) (s : MachineState) (pc : s.pc=4) (hk : s.indices 0=k)
    (hz : s.indices 1=0) (ho : s.indices 2=1) (ht : s.registers 4=2) :
    ∃ t f,execute dyadicProgram t s=some f ∧ Halted dyadicProgram f ∧
      f.registers 2=s.registers 2+dyadicSelect k (s.registers 0) (s.registers 1) ∧ t≤7*k+1 ∧ DyadicFrame s f := by
  induction k generalizing s with
  | zero =>
    exact ⟨1,{s with pc:=11},by simp [execute,step,dyadicProgram,pc,hk,hz],rfl,by simp [dyadicSelect],
      by omega,⟨rfl,fun _ _=>rfl,fun _ _=>rfl⟩⟩
  | succ k ih =>
    by_cases small : s.registers 0<s.registers 1/2
    · let r:=dyadicRoundLow s k
      obtain ⟨t,f,ex,halt,value,cost,frame⟩:=ih r rfl (by simp [r,dyadicRoundLow]) (by simp [r,dyadicRoundLow,hz])
        (by simp [r,dyadicRoundLow,ho]) (by simp [r,dyadicRoundLow,ht])
      refine ⟨5+t,f,?_,halt,?_,by omega,(low_frame ..).trans frame⟩
      · rw [execute_add,dyadicRoundLow_execution s k pc hk hz ho ht small];exact ex
      · simpa [r,dyadicRoundLow,dyadicSelect,small] using value
    · let r:=dyadicRoundHigh s k
      obtain ⟨t,f,ex,halt,value,cost,frame⟩:=ih r rfl (by simp [r,dyadicRoundHigh]) (by simp [r,dyadicRoundHigh,hz])
        (by simp [r,dyadicRoundHigh,ho]) (by simp [r,dyadicRoundHigh,ht])
      refine ⟨7+t,f,?_,halt,?_,by omega,(high_frame ..).trans frame⟩
      · rw [execute_add,dyadicRoundHigh_execution s k pc hk hz ho ht small];exact ex
      · simpa [r,dyadicRoundHigh,dyadicSelect,small,add_assoc] using value

def selectReady (s : MachineState) : MachineState :=
  {s with
   pc := 4
   registers := Function.update (Function.update s.registers 4 2) 2 0
   indices := Function.update (Function.update s.indices 1 0) 2 1}

theorem select_in_ram (s : MachineState) (pc : s.pc=0) :
    ∃ t f,execute dyadicProgram t s=some f ∧ Halted dyadicProgram f ∧
      f.registers 2=dyadicSelect (s.indices 0) (s.registers 0) (s.registers 1) ∧ t≤7*s.indices 0+5 ∧ DyadicFrame s f := by
  have boot : execute dyadicProgram 4 s=some (selectReady s) := by simp [execute,step,dyadicProgram,pc,selectReady]
  have frame : DyadicFrame s (selectReady s) := by
    refine ⟨rfl,?_,?_⟩
    · intro i hi;simp [selectReady,show i≠1 by omega,show i≠2 by omega]
    · intro i hi;simp [selectReady,show i≠4 by omega,show i≠2 by omega]
  obtain ⟨t,f,ex,halt,value,cost,ff⟩:=loop_frame (s.indices 0) (selectReady s) rfl
    (by simp [selectReady]) (by simp [selectReady]) (by simp [selectReady]) (by simp [selectReady])
  refine ⟨4+t,f,?_,halt,?_,by omega,frame.trans ff⟩
  · rw [execute_add,boot];exact ex
  · simpa [selectReady] using value

end NLARootBatch.Packed
end
