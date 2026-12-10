module

public import SpectralRegularisation.Implementation.RootBatchReferenceSquaredScaleWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def readSquare : Program := [.indexAdd 171241 1 1 1,.indexAdd 171241 114003 171241 2,.read 171206 171241 3,.halt]
def squareState (a : MachineState) : MachineState :=
  let p:=a.indices 114003+2*a.indices 1
  {a with pc:=3,indices:=Function.update a.indices 171241 p,registers:=Function.update a.registers 171206 (a.memory p)}

def cachedScale := sequenceProgram readSquare scaleProgram

theorem cached_scale (s : MachineState) (pc : s.pc=0) (w : ℝ) (nonneg : 0≤w)
    (word : s.memory (s.indices 114003+2*s.indices 1)=w^2) :
    ∃ f, execute cachedScale (3*NLARootRealDyadicCount.ceiling w+7) s=some f ∧
      Halted cachedScale f ∧ f.registers 171207=(2:ℝ)^NLARootRealDyadicCount.ceiling w ∧
      f.memory=s.memory ∧ (∀ j, j≠171241 → f.indices j=s.indices j) ∧
      (∀ j, j≠171206 → j≠171207 → j≠171208 → f.registers j=s.registers j) := by
  have prep : execute readSquare 3 s=some (squareState s) := by
    simp [readSquare,squareState,execute,step,pc,two_mul]
  have halt : Halted readSquare (squareState s) := rfl
  let a : MachineState := {squareState s with pc:=0}
  have h : a.registers 171206=w^2 := by simpa [a,squareState] using word
  obtain ⟨f,ex,hh,out,ix,mem,regs⟩:=dyadic_scale_execution a w rfl nonneg h
  have composed:=execute_sequence _ _ _ _ _ _ _ prep halt ex
  refine ⟨_,by simpa only [cachedScale,show 3+1+(3*NLARootRealDyadicCount.ceiling w+3)=3*NLARootRealDyadicCount.ceiling w+7 by omega]
    using composed,halted_sequence _ _ _ hh,out,mem,?_,?_⟩
  · intro j neq
    change f.indices j=s.indices j
    exact (congrFun ix j).trans (Function.update_of_ne neq _ _)
  · intro j a0 a1 a2
    change f.registers j=s.registers j
    exact (regs j a1 a2).trans (Function.update_of_ne a0 _ _)

end NLARootBatch.ReferenceTransport
end
