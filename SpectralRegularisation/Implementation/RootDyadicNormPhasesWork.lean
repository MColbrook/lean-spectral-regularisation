module

public import SpectralRegularisation

@[expose] public section

/-! A scalar dyadic estimate uses only existing literal, multiplication and
comparison instructions. Positive squared norms are the only inputs;
a vector wrapper must compute that norm and handle zero separately. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDyadicNormEstimate
open DeterministicSpectralRegularisation

def normProgram : Program := [
  .literal 1 1 1, .literal 2 1 2,
  .literal 3 2 3, .literal 4 4 4,
  .literal 5 (1/2) 5, .literal 6 (1/4) 6,
  .mul 7 0 4 7,
  .branchLT 2 0 8 11,
  .mul 1 1 3 9, .mul 2 2 4 10, .copy 0 0 7,
  .branchLT 7 2 12 15,
  .mul 1 1 5 13, .mul 2 2 6 14, .copy 0 0 11,
  .halt]

def atScale (initial : MachineState) (pc : ℕ) (d : ℝ) : MachineState :=
  {initial with pc := pc, registers := fun i =>
    if i=1 then d else if i=2 then d^2 else if i=3 then 2
    else if i=4 then 4 else if i=5 then 1/2 else if i=6 then 1/4
    else if i=7 then 4*initial.registers 0 else initial.registers i}

theorem normProgram_length : normProgram.length=16 := rfl

theorem atScale_input (initial : MachineState) (pc : ℕ) (d : ℝ) :
    (atScale initial pc d).registers 0=initial.registers 0 := by
  simp [atScale]

theorem atScale_frame (initial : MachineState) (pc : ℕ) (d : ℝ) :
    (atScale initial pc d).indices=initial.indices ∧
    (atScale initial pc d).memory=initial.memory ∧
    (∀ i, 8 ≤ i → (atScale initial pc d).registers i=initial.registers i) := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  simp [atScale, show i≠1 by omega, show i≠2 by omega,
    show i≠3 by omega, show i≠4 by omega, show i≠5 by omega,
    show i≠6 by omega, show i≠7 by omega]

theorem norm_setup (initial : MachineState) (hp : initial.pc=0) :
    execute normProgram 7 initial=some (atScale initial 7 1) := by
  simp [execute,step,normProgram,hp,atScale,Function.update_apply]
  funext i
  by_cases h1 : i=1
  · simp [h1]
  by_cases h2 : i=2
  · simp [h2]
  by_cases h3 : i=3
  · simp [h3]
  by_cases h4 : i=4
  · simp [h4]
  by_cases h5 : i=5
  · simp [h5]
  by_cases h6 : i=6
  · simp [h6]
  by_cases h7 : i=7
  · simp [h7]
    ring
  · simp [h1,h2,h3,h4,h5,h6,h7]

theorem norm_grow_body (initial : MachineState) (d : ℝ)
    (h : d^2 < initial.registers 0) :
    execute normProgram 4 (atScale initial 7 d)=some (atScale initial 7 (2*d)) := by
  simp [execute,step,normProgram,atScale,h,Function.update_apply]
  funext i
  by_cases h1 : i=1
  · simp [h1]
    ring
  by_cases h2 : i=2
  · simp [h2]
    ring
  by_cases h0 : i=0
  · simp [h0]
  · simp [h1,h2,h0]

theorem norm_grow_exit (initial : MachineState) (d : ℝ)
    (h : initial.registers 0 ≤ d^2) :
    execute normProgram 1 (atScale initial 7 d)=some (atScale initial 11 d) := by
  simp [execute,step,normProgram,atScale,not_lt.mpr h]

theorem norm_shrink_body (initial : MachineState) (d : ℝ)
    (h : 4*initial.registers 0 < d^2) :
    execute normProgram 4 (atScale initial 11 d)=some (atScale initial 11 (d/2)) := by
  simp [execute,step,normProgram,atScale,h,Function.update_apply]
  funext i
  by_cases h1 : i=1
  · simp [h1]
    ring
  by_cases h2 : i=2
  · simp [h2]
    ring
  by_cases h0 : i=0
  · simp [h0]
  · simp [h1,h2,h0]

theorem norm_finish (initial : MachineState) (d : ℝ)
    (h : d^2 ≤ 4*initial.registers 0) :
    execute normProgram 1 (atScale initial 11 d)=some (atScale initial 15 d) ∧
      Halted normProgram (atScale initial 15 d) := by
  simp [execute,step,normProgram,atScale,not_lt.mpr h,Halted]

end NLARootDyadicNormEstimate
end
