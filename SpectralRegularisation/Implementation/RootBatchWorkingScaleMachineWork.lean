module

public import SpectralRegularisation.Implementation.RootBatchWorkingScaleSelectionWork
public import SpectralRegularisation.Implementation.DyadicCoarseBracketMachineWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLADyadicCoarseBracketMachine

def prepareScale : Program := [.literal 132601 1 1,.literal 11 2 2,.branchLT 132601 132600 4 3,
  .copy 10 132600 5,.div 10 132601 132600 5,.halt]
def scalePrepared (a : MachineState) (r : ℝ) : MachineState :=
  {a with pc:=5,registers:=Function.update (Function.update (Function.update a.registers 132601 1) 11 2) 10 ((lowerLength r)^2)}

theorem prepare_scale (a : MachineState) (pc : a.pc=0) (r : ℝ) (rp : 0<r) (w : a.registers 132600=r^2) :
    execute prepareScale 4 a=some (scalePrepared a r) ∧ Halted prepareScale (scalePrepared a r) := by
  by_cases large : 1<r
  · have t : 1<r^2:=by nlinarith [sq_nonneg (r-1)]
    exact ⟨by simp [execute,step,prepareScale,pc,scalePrepared,w,t,lowerLength,large,inv_pow,one_div,rp.ne'],rfl⟩
  · have t : ¬1<r^2:=by apply not_lt.mpr;simpa only [one_pow] using pow_le_pow_left₀ rp.le (le_of_not_gt large) 2
    exact ⟨by simp [execute,step,prepareScale,pc,scalePrepared,w,t,lowerLength,large],rfl⟩

def chooseScale : Program := [.literal 132601 1 1,.literal 132602 2 2,.mul 132603 201 201 3,
  .add 132604 10 10 4,.branchLT 132604 132603 5 6,.div 132605 201 132602 7,.copy 132605 201 7,
  .branchLT 132601 132600 8 9,.div 132605 132601 132605 10,.copy 132605 132605 10,.halt]
def chosenState (s : MachineState) (u w v : ℝ) : MachineState :=
  {s with pc:=10,registers:=Function.update (Function.update (Function.update (Function.update (Function.update
    s.registers 132601 1) 132602 2) 132603 (u*u)) 132604 (w+w)) 132605 v}

theorem choose_scale (s : MachineState) (pc : s.pc=0) (r u : ℝ) (rp : 0<r) (up : 0<u)
    (word : s.registers 132600=r^2) (small : s.registers 10=(lowerLength r)^2) (bin : s.registers 201=u) :
    execute chooseScale 8 s=some (chosenState s u ((lowerLength r)^2) (restoredScale r u)) ∧
    Halted chooseScale (chosenState s u ((lowerLength r)^2) (restoredScale r u)) := by
  have nz : u≠0:=up.ne'
  have hz : u/2≠0:=by positivity
  by_cases inv : 1<r
  · have t : 1<r^2:=by nlinarith [sq_nonneg (r-1)]
    by_cases low : 2*(lowerLength r)^2<u^2
    · have l : (lowerLength r)^2+(lowerLength r)^2<u*u:=by simpa only [two_mul,pow_two] using low
      exact ⟨by simp [execute,step,chooseScale,pc,chosenState,small,word,bin,l,t,low,restoredScale,inv,nearestUpper,one_div,hz],rfl⟩
    · have l : ¬(lowerLength r)^2+(lowerLength r)^2<u*u:=by simpa only [two_mul,pow_two] using low
      exact ⟨by simp [execute,step,chooseScale,pc,chosenState,small,word,bin,l,t,low,restoredScale,inv,nearestUpper,one_div,nz],rfl⟩
  · have t : ¬1<r^2:=by apply not_lt.mpr;simpa only [one_pow] using pow_le_pow_left₀ rp.le (le_of_not_gt inv) 2
    by_cases low : 2*(lowerLength r)^2<u^2
    · have l : (lowerLength r)^2+(lowerLength r)^2<u*u:=by simpa only [two_mul,pow_two] using low
      exact ⟨by simp [execute,step,chooseScale,pc,chosenState,small,word,bin,l,t,low,restoredScale,inv,nearestUpper],rfl⟩
    · have l : ¬(lowerLength r)^2+(lowerLength r)^2<u*u:=by simpa only [two_mul,pow_two] using low
      exact ⟨by simp [execute,step,chooseScale,pc,chosenState,small,word,bin,l,t,low,restoredScale,inv,nearestUpper],rfl⟩
end NLARootBatch.Packed
end
