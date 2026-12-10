module

/- Actual comparison of the computed count with ordinary cached g/h.
   Tags0/1/2 mean run the shell scan / return circle / return cluster.
   This finite controller changes no real register or memory word. -/
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusCountBranchMachine
open DeterministicSpectralRegularisation

def countBranchProgram : Program := [
  .indexLiteral 3 0 1,
  .indexBranchLT 1 4401 5 2,
  .indexBranchLT 4402 1 4 3,
  .indexLiteral 3 1 5,
  .indexLiteral 3 2 5,
  .halt]

def branchState (tag : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc:=5
    indices:=Function.update s.indices 3 tag}

theorem countBranchProgram_length : countBranchProgram.length=6 := by decide

theorem branchState_halted (tag : ℕ) (s : MachineState) :
    Halted countBranchProgram (branchState tag s) := by
  simp [Halted,countBranchProgram,branchState]

theorem small_count_execute (k g : ℕ) (s : MachineState) (hpc : s.pc=0)
    (hK : s.indices 1=k) (hG : s.indices 4401=g) (hkg : k < g) :
    execute countBranchProgram 2 s=some (branchState 0 s) := by
  simp [execute,step,countBranchProgram,branchState,hpc,hK,hG,hkg]

theorem balanced_count_execute (k g h : ℕ) (s : MachineState) (hpc : s.pc=0)
    (hK : s.indices 1=k) (hG : s.indices 4401=g) (hH : s.indices 4402=h)
    (hgk : g ≤ k) (hkh : k ≤ h) :
    execute countBranchProgram 4 s=some (branchState 1 s) := by
  simp [execute,step,countBranchProgram,branchState,hpc,hK,hG,hH,
    not_lt_of_ge hgk,not_lt_of_ge hkh,Function.update_idem]

theorem large_count_execute (k g h : ℕ) (s : MachineState) (hpc : s.pc=0)
    (hK : s.indices 1=k) (hG : s.indices 4401=g) (hH : s.indices 4402=h)
    (hgh : g ≤ h) (hhk : h < k) :
    execute countBranchProgram 4 s=some (branchState 2 s) := by
  have hkg : ¬ k < g := by omega
  simp [execute,step,countBranchProgram,branchState,hpc,hK,hG,hH,hkg,hhk,
    Function.update_idem]

theorem branchState_frames (tag : ℕ) (s : MachineState) :
    (branchState tag s).memory=s.memory ∧ (branchState tag s).registers=s.registers ∧
    (branchState tag s).indices 3=tag ∧
    (∀ i, i≠3 → (branchState tag s).indices i=s.indices i) := by
  refine ⟨rfl,rfl,by simp [branchState],?_⟩
  intro i hi
  exact Function.update_of_ne hi _ _

theorem countBranchProgram_correct (k g h : ℕ) (hgh : g ≤ h)
    (s : MachineState) (hpc : s.pc=0) (hK : s.indices 1=k)
    (hG : s.indices 4401=g) (hH : s.indices 4402=h) :
    ∃ ticks tag, ticks ≤ 4 ∧ execute countBranchProgram ticks s=some (branchState tag s) ∧
      ((tag=0 ∧ ticks=2 ∧ k < g) ∨
       (tag=1 ∧ ticks=4 ∧ g ≤ k ∧ k ≤ h) ∨
       (tag=2 ∧ ticks=4 ∧ h < k)) := by
  by_cases hSmall : k < g
  · exact ⟨2,0,by decide,small_count_execute k g s hpc hK hG hSmall,Or.inl ⟨rfl,rfl,hSmall⟩⟩
  · by_cases hLarge : h < k
    · exact ⟨4,2,le_rfl,large_count_execute k g h s hpc hK hG hH hgh hLarge,
        Or.inr (Or.inr ⟨rfl,rfl,hLarge⟩)⟩
    · have hgk : g ≤ k := by omega
      have hkh : k ≤ h := by omega
      exact ⟨4,1,le_rfl,balanced_count_execute k g h s hpc hK hG hH hgk hkh,
        Or.inr (Or.inl ⟨rfl,rfl,hgk,hkh⟩)⟩

end NLAAnnulusCountBranchMachine
end
