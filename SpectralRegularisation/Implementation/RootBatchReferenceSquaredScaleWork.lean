module

public import SpectralRegularisation.Implementation.RootBatchReferenceActualDualScalesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation

/-- From a physical squared norm in real register 171206, return the first
dyadic upper bound for the norm in real register 171207, using comparisons
and multiplications. All index registers and all memory words are preserved. -/
def scaleProgram : Program := [
  .literal 171207 1 1,.mul 171208 171207 171207 2,
  .branchLT 171208 171206 3 4,.add 171207 171207 171207 1,.halt]

def probe (s : MachineState) (k : ℕ) : MachineState := {s with pc:=1, registers:=Function.update s.registers 171207 ((2:ℝ)^k)}

theorem next (s : MachineState) (w : ℝ) (k : ℕ) (sq : s.registers 171206=w^2)
    (more : (2:ℝ)^k<w) :
    ∃ f, execute scaleProgram 3 (probe s k)=some (probe f (k+1)) ∧
      f.indices=s.indices ∧ f.memory=s.memory ∧
      (∀ i, i≠171208 → f.registers i=s.registers i) := by
  let z := (2:ℝ)^k
  have pos : 0<z := by dsimp [z]; positivity
  have cmp : z*z<w^2 := by nlinarith only [mul_pos (sub_pos.mpr more) (show 0<w+z by linarith)]
  let f : MachineState := {s with registers:=Function.update s.registers 171208 (z*z)}
  refine ⟨f,?_,rfl,rfl,?_⟩
  · have cmp' : (2:ℝ)^k*(2:ℝ)^k<w*w := by simpa only [z,pow_two] using cmp
    simp [execute,step,scaleProgram,probe,Function.update_apply,sq,cmp',pow_succ,f,z]
    funext i
    by_cases h : i=171207 <;> by_cases h' : i=171208 <;> simp [h,h',Function.update_apply] <;> ring
  · intro i h; simp [f,Function.update_apply,h]

theorem dyadic_scale_execution (s : MachineState) (w : ℝ) (pc : s.pc=0)
    (nonneg : 0≤w) (sq : s.registers 171206=w^2) :
    ∃ f, execute scaleProgram (3*NLARootRealDyadicCount.ceiling w+3) s=some f ∧
      Halted scaleProgram f ∧ f.registers 171207=(2:ℝ)^NLARootRealDyadicCount.ceiling w ∧
      f.indices=s.indices ∧ f.memory=s.memory ∧
      (∀ i, i≠171207 → i≠171208 → f.registers i=s.registers i) := by
  let c := NLARootRealDyadicCount.ceiling w
  have loop (k r : ℕ) (sum : k+r=c) (start : MachineState) (h : start.registers 171206=w^2) :
      ∃ f, execute scaleProgram (3*r+2) (probe start k)=some f ∧
        Halted scaleProgram f ∧ f.registers 171207=(2:ℝ)^c ∧
        f.indices=start.indices ∧ f.memory=start.memory ∧
        (∀ i, i≠171207 → i≠171208 → f.registers i=start.registers i) := by
    induction r generalizing k start with
    | zero =>
      have eq : k=c := by omega
      subst k
      let z := (2:ℝ)^c
      have cap : w≤z := NLARootRealDyadicCount.ceiling_spec w
      have cmp : ¬z*z<w^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr cap) (show 0≤z+w by linarith)]
      let f : MachineState := {(probe start c) with pc:=4, registers:=Function.update (probe start c).registers 171208 (z*z)}
      refine ⟨f,?_,rfl,?_,rfl,rfl,?_⟩
      · change ¬(2:ℝ)^c*(2:ℝ)^c<w^2 at cmp
        simp [execute,step,scaleProgram,probe,f,h,cmp,z,Function.update_apply]
      · simp [f,probe]
      · intro i a b; simp [f,probe,Function.update_apply,a,b]
    | succ r ih =>
      obtain ⟨s',forward,ii,mm,rr⟩:=next start w k h (NLARootRealDyadicCount.ceiling_min w k (by omega))
      obtain ⟨f,all,hf,out,ix,mem,frame⟩:=ih (k+1) (by omega) s' ((rr 171206 (by decide)).trans h)
      refine ⟨f,?_,hf,out,ix.trans ii,mem.trans mm,?_⟩
      · rw [show 3*(r+1)+2=3+(3*r+2) by omega,execute_add,forward,Option.bind_some];exact all
      · intro i a b;exact (frame i a b).trans (rr i b)
  obtain ⟨f,all,hf,out,ix,mem,frame⟩:=loop 0 c (by omega) s sq
  have first : execute scaleProgram 1 s=some (probe s 0) := by simp [execute,step,scaleProgram,probe,pc]
  refine ⟨f,?_,hf,out,ix,mem,frame⟩
  rw [show 3*NLARootRealDyadicCount.ceiling w+3=1+(3*c+2) by dsimp [c];omega,execute_add,first,Option.bind_some]
  exact all

end NLARootBatch.ReferenceTransport
end
