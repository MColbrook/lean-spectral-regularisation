module

public import SpectralRegularisation.Implementation.RootBatchReferencePrecisionStoresWork
public import SpectralRegularisation.Implementation.RootBatchReferencePrecisionBudgetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
namespace NLARootBatch.ReferencePrecisionMachine
open DeterministicSpectralRegularisation NLARootBatch.ReferencePrecision

def afterRow (s : MachineState) (l : ℕ) := written (probe (entered s) 18 l)

theorem row_execution (s : MachineState) (L w : ℕ) (pc : s.pc=8)
    (next : s.indices 171000 < s.indices 0) (one : s.indices 171001=1)
    (base : s.registers 171000 = (sharedBits L : ℝ))
    (weight : s.memory (s.indices 114012+s.indices 171000)=(w:ℝ)) :
    execute program (3*recordLevel L w+16) s=some (afterRow s (recordLevel L w)) := by
  let l := recordLevel L w
  have key : NLARootRealDyadicCount.ceiling ((entered s).registers 171001)=l := by
    simp [entered,l,recordLevel,base,weight,Nat.cast_add]
  have oneR : (entered s).registers 171004 = 1 := by simp [entered]
  have count := loop (entered s) oneR 0 l (by omega)
  rw [key] at count
  have leave := write_row (probe (entered s) 18 l) rfl (by simpa [probe,entered] using one)
  change execute program (3*l+16) s=some (afterRow s l)
  rw [show 3*l+16=7+((3*l+1)+8) by omega,execute_add,begin_row s pc next,Option.bind_some,
    execute_add,count,Option.bind_some]
  exact leave

theorem row_state (s : MachineState) (l : ℕ) :
    (afterRow s l).pc=8 ∧
    (afterRow s l).indices 171000=s.indices 171000+1 ∧
    (afterRow s l).indices 171002=s.indices 171002+3 ∧
    (∀ i, i≠171000 → i≠171002 → i≠171003 → (afterRow s l).indices i=s.indices i) ∧
    (∀ (i : ℕ), (i < 171001 ∨ 171005 < i) → (afterRow s l).registers i=s.registers i) ∧
    (afterRow s l).memory=threeWords s.memory (s.indices 171002)
      (-(l:ℝ)) (s.indices 171000:ℝ) ((2:ℝ)^l) := by
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [afterRow,written,entered,probe]
  · simp [afterRow,written,entered,probe]
  · intro i a b c
    simp [afterRow,written,entered,probe,Function.update_apply,a,b,c]
  · intro i h
    simp [afterRow,written,entered,probe,Function.update_apply,
      show i≠171001 by omega,show i≠171002 by omega,show i≠171003 by omega,
      show i≠171004 by omega,show i≠171005 by omega]
  · simp [afterRow,written,entered,probe]

theorem words_frame (memory : ℕ→ℝ) (a : ℕ) (k l b : ℝ) (x : ℕ)
    (h : x<a ∨ a+3≤x) : threeWords memory a k l b x=memory x := by
  simp [threeWords,Function.update_apply,show x≠a by omega,show x≠a+1 by omega,show x≠a+2 by omega]

theorem words_three (memory : ℕ→ℝ) (a : ℕ) (k l b : ℝ) :
    threeWords memory a k l b a=k ∧ threeWords memory a k l b (a+1)=l ∧
      threeWords memory a k l b (a+2)=b := by
  simp [threeWords,Function.update_apply]

end NLARootBatch.ReferencePrecisionMachine
end
