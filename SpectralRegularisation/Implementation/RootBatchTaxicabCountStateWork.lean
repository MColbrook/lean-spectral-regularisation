module

public import SpectralRegularisation.Implementation.RootBatchTaxicabCountCellWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
namespace NLARootBatchTaxicabCount
open DeterministicSpectralRegularisation

def initialized (s : MachineState) : MachineState :=
  {s with
    pc := 12
    registers := Function.update (Function.update s.registers 131400 (s.registers 114001 ^ 2)) 131416 0
    indices := Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update (Function.update
      s.indices 131405 1) 131406 2) 131407 0) 114013 0) 131408 0) 131401 (s.indices 114002))
      131402 (s.indices 114003)) 131403 (s.indices 114300)) 131404 (s.indices 31)) 114011 (s.indices 31)}

theorem initialize_count (a : MachineState) (pc : a.pc = 0) :
    execute program 12 a = some (initialized a) := by
  simp [execute, step, program, initialized, pc, pow_two]

def scoreAt (a : MachineState) (i : ℕ) : ℝ :=
  a.memory (a.indices 114002+2*i) * a.memory (a.indices 114003+2*i) /
    (a.memory (a.indices 114300+i))^2

def prefixCount (a : MachineState) : ℕ → ℕ
  | 0 => 0
  | i+1 => prefixCount a i + if a.registers 114001 ^ 2 < scoreAt a i then 1 else 0

def protectedIndex (i : ℕ) : Prop :=
  i ≠ 114011 ∧ i ≠ 114013 ∧ (i < 131401 ∨ 131408 < i)

structure AtRow (a s : MachineState) (k : ℕ) : Prop where
  pc : s.pc = 12
  one : s.indices 131405 = 1
  two : s.indices 131406 = 2
  zero : s.indices 131407 = 0
  cursor : s.indices 131408 = k
  alpha : s.indices 131401 = a.indices 114002+2*k
  beta : s.indices 131402 = a.indices 114003+2*k
  gap : s.indices 131403 = a.indices 114300+k
  destination : s.indices 131404 = a.indices 31+2*k
  base : s.indices 114011 = a.indices 31
  count : s.indices 114013 = prefixCount a k
  dimension : s.indices 0 = a.indices 0
  threshold : s.registers 131400 = a.registers 114001 ^ 2
  imagZero : s.registers 131416 = 0
  indices : ∀ i, protectedIndex i → s.indices i = a.indices i
  reals : ∀ i, i < 131400 ∨ 131416 < i → s.registers i = a.registers i
  memory : ∀ i, i < a.indices 31 ∨ a.indices 31+2*k ≤ i → s.memory i = a.memory i
  scores : ∀ i, i < k → s.memory (a.indices 31+2*i) = scoreAt a i ∧
    s.memory (a.indices 31+2*i+1) = 0

theorem initial_row (a : MachineState) : AtRow a (initialized a) 0 := by
  constructor
  all_goals try (solve | simp [initialized, prefixCount])
  · intro j prop
    obtain ⟨p1,p2,range⟩ := prop
    simp [initialized,p1,p2,show j≠131401 by omega,show j≠131402 by omega,
      show j≠131403 by omega,show j≠131404 by omega,show j≠131405 by omega,show j≠131406 by omega,
      show j≠131407 by omega,show j≠131408 by omega]
  · intro j hj
    simp [initialized,show j≠131400 by omega,show j≠131416 by omega]

structure Inputs (a : MachineState) : Prop where
  alpha : a.indices 114002+2*a.indices 0 ≤ a.indices 31
  beta : a.indices 114003+2*a.indices 0 ≤ a.indices 31
  gap : a.indices 114300+a.indices 0 ≤ a.indices 31
  nonzero : ∀ i, i < a.indices 0 → a.memory (a.indices 114300+i) ≠ 0

theorem read_current {a s : MachineState} {k : ℕ} (h : AtRow a s k) (live : Inputs a)
    (hk : k < a.indices 0) :
    s.memory (s.indices 131403) ≠ 0 ∧ quotient s = scoreAt a k := by
  have A := live.alpha
  have B := live.beta
  have G := live.gap
  have ga := h.memory (a.indices 114300+k) (Or.inl (by omega))
  have aa := h.memory (a.indices 114002+2*k) (Or.inl (by omega))
  have ba := h.memory (a.indices 114003+2*k) (Or.inl (by omega))
  rw [h.gap,ga]
  exact ⟨live.nonzero k hk,by simp only [quotient,scoreAt,h.alpha,h.beta,h.gap,aa,ba,ga]⟩

end NLARootBatchTaxicabCount
end
