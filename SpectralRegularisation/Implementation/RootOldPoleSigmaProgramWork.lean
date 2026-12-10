module

public import SpectralRegularisation.Implementation.RootOldPoleDiscriminantWork

@[expose] public section

/-! The actual equal-length minimum selection for the old-pole scale.
Input Nat106000=n; REAL106120=h,106121=G0,106122=8^(n*(n-1)).
The power producer is a separate stage. Every denominator is guarded and
all natural registers and memory are preserved. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleSigmaProgram
open DeterministicSpectralRegularisation NLARootOldPoleDiscriminant

def sigmaProgram : Program := [
  .indexToReal 106111 106000 1,
  .mul 106126 106111 106111 2,.mul 106127 106126 106111 3,
  .mul 106128 106127 106126 4,.mul 106129 106128 106128 5,
  .div 106130 106120 106129 6,.literal 106131 1024 7,
  .mul 106132 106131 106127 8,.mul 106132 106132 106122 9,
  .div 106133 106121 106132 10,.branchLT 106130 106133 11 12,
  .copy 106134 106130 13,.copy 106134 106133 13,.halt]

def computed (s : MachineState) : MachineState :=
  let n := (s.indices 106000:ℝ)
  let n2 := n*n
  let n3 := n2*n
  let n5 := n3*n2
  let n10 := n5*n5
  let a := s.registers 106120/n10
  let den := (1024*n3)*s.registers 106122
  let b := s.registers 106121/den
  {s with
    pc := 13
    registers := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.registers 106111 n) 106126 n2) 106127 n3)
      106128 n5) 106129 n10) 106130 a) 106131 1024) 106132 den) 106133 b)
      106134 (if a < b then a else b)}

theorem sigmaProgram_length : sigmaProgram.length=14 := rfl

theorem sigmaProgram_correct (s : MachineState) (hp : s.pc=0)
    (hn : 1 ≤ s.indices 106000) (hPow : 0 < s.registers 106122) :
    execute sigmaProgram 12 s=some (computed s) ∧ Halted sigmaProgram (computed s) := by
  have hN : (0:ℝ) < (s.indices 106000:ℝ) := by
    exact_mod_cast (show 0 < s.indices 106000 by omega)
  have hTen :
      (((s.indices 106000:ℝ)*(s.indices 106000:ℝ)*(s.indices 106000:ℝ)*
        ((s.indices 106000:ℝ)*(s.indices 106000:ℝ)))*
       ((s.indices 106000:ℝ)*(s.indices 106000:ℝ)*(s.indices 106000:ℝ)*
        ((s.indices 106000:ℝ)*(s.indices 106000:ℝ))))≠0 := by positivity
  have hDen : (1024*((s.indices 106000:ℝ)*(s.indices 106000:ℝ)*(s.indices 106000:ℝ)))*
      s.registers 106122≠0 := by positivity
  constructor
  · by_cases h : s.registers 106120/
        (((s.indices 106000:ℝ)*(s.indices 106000:ℝ)*(s.indices 106000:ℝ)*
          ((s.indices 106000:ℝ)*(s.indices 106000:ℝ)))*
         ((s.indices 106000:ℝ)*(s.indices 106000:ℝ)*(s.indices 106000:ℝ)*
          ((s.indices 106000:ℝ)*(s.indices 106000:ℝ)))) <
        s.registers 106121/((1024*((s.indices 106000:ℝ)*(s.indices 106000:ℝ)*
          (s.indices 106000:ℝ)))*s.registers 106122)
    · simp [execute,step,sigmaProgram,hp,computed,hTen,hDen,h]
    · simp [execute,step,sigmaProgram,hp,computed,hTen,hDen,h]
  · rfl

theorem select_min (a b : ℝ) : (if a < b then a else b)=min a b := by
  by_cases h : a < b
  · rw [if_pos h,min_eq_left h.le]
  · rw [if_neg h,min_eq_right (le_of_not_gt h)]

theorem computed_sigma (s : MachineState)
    (hPow : s.registers 106122=(8:ℝ)^((s.indices 106000)*(s.indices 106000-1))) :
    (computed s).registers 106134=starterScale (s.indices 106000)
      (s.registers 106120) (s.registers 106121) := by
  simp only [computed,Function.update_self,select_min]
  have h10 : (((s.indices 106000:ℝ)*(s.indices 106000:ℝ)*(s.indices 106000:ℝ)*
      ((s.indices 106000:ℝ)*(s.indices 106000:ℝ)))*
    ((s.indices 106000:ℝ)*(s.indices 106000:ℝ)*(s.indices 106000:ℝ)*
      ((s.indices 106000:ℝ)*(s.indices 106000:ℝ))))=(s.indices 106000:ℝ)^10 := by ring
  have h3 : (s.indices 106000:ℝ)*(s.indices 106000:ℝ)*(s.indices 106000:ℝ)=
      (s.indices 106000:ℝ)^3 := by ring
  rw [h10,h3,hPow]
  rfl

theorem computed_frame (s : MachineState) :
    (computed s).memory=s.memory ∧ (computed s).indices=s.indices ∧
      (computed s).registers 106120=s.registers 106120 ∧
      (computed s).registers 106121=s.registers 106121 ∧
      (computed s).registers 106122=s.registers 106122 ∧
      ∀ i,(i < 106111 ∨ 106135 ≤ i) → (computed s).registers i=s.registers i := by
  refine ⟨rfl,rfl,by simp [computed],by simp [computed],by simp [computed],?_⟩
  intro i hi
  simp only [computed,Function.update_of_ne (by omega : i≠106134),
    Function.update_of_ne (by omega : i≠106133),Function.update_of_ne (by omega : i≠106132),
    Function.update_of_ne (by omega : i≠106131),Function.update_of_ne (by omega : i≠106130),
    Function.update_of_ne (by omega : i≠106129),Function.update_of_ne (by omega : i≠106128),
    Function.update_of_ne (by omega : i≠106127),Function.update_of_ne (by omega : i≠106126),
    Function.update_of_ne (by omega : i≠106111)]

end NLARootOldPoleSigmaProgram
end
