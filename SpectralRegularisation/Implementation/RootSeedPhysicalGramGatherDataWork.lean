module

public import SpectralRegularisation.Implementation.RootSeedPhysicalGramParametersWork
public import SpectralRegularisation.Implementation.RootSeedPhysicalGramControlWork

@[expose] public section

/-! A loop invariant for actual paired complex column gathering. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPhysicalGramGatherData
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramProgram
  NLARootSeedPhysicalGramState NLARootSeedPhysicalGramParameters
  NLARootSeedPhysicalGramControl

structure Invariant (n source output reference residual frontier j k : ℕ)
    (initial s : MachineState) : Prop
    extends Parameters n source output reference residual frontier s where
  pc : s.pc = address 3
  counter : s.indices 92023 = k
  sourcePointer : s.indices 92020 = source+2*(k*n+j)
  referencePointer : s.indices 92021 = reference+2*k
  residualPointer : s.indices 92022 = residual+2*k
  words : ∀ a,a < k →
    s.memory (reference+2*a) = initial.memory (source+2*(a*n+j)) ∧
    s.memory (reference+2*a+1) = initial.memory (source+2*(a*n+j)+1) ∧
    s.memory (residual+2*a) = initial.memory (source+2*(a*n+j)) ∧
    s.memory (residual+2*a+1) = initial.memory (source+2*(a*n+j)+1)
  memory : ∀ a,a < reference ∨ frontier ≤ a → s.memory a = initial.memory a
  indices : ∀ i,i < 92020 ∨ 92024 ≤ i → s.indices i = initial.indices i
  reals : ∀ i,200 ≤ i → s.registers i = initial.registers i

theorem setup_parameters (n source output reference residual frontier : ℕ) (s : MachineState)
    (h : Parameters n source output reference residual frontier s) :
    Parameters n source output reference residual frontier (columnSetupState s) := by
  apply h.transfer
  intro i hi
  simp [fixedIndices] at hi
  rcases hi with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi <;>
    subst i <;> simp [columnSetupState]

theorem round_parameters (n source output reference residual frontier : ℕ) (s : MachineState)
    (h : Parameters n source output reference residual frontier s) :
    Parameters n source output reference residual frontier (columnRoundState s) := by
  apply h.transfer
  intro i hi
  simp [fixedIndices] at hi
  rcases hi with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi <;>
    subst i <;> simp [columnRoundState]

theorem setup_invariant (n source output reference residual frontier j : ℕ)
    (initial : MachineState) (h : Parameters n source output reference residual frontier initial)
    (hj : initial.indices 92010 = j) :
    Invariant n source output reference residual frontier j 0 initial
      (callResult 2 3 (columnSetupState initial)) := by
  refine ⟨(setup_parameters _ _ _ _ _ _ initial h).call_transfer 2 3,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [callResult,NLAToomDFSController.jumpState,relocateState,columnSetupState]
  · simp [callResult,NLAToomDFSController.jumpState,relocateState,columnSetupState,h.input,hj,h.two,Nat.mul_comm]
  · simp [callResult,NLAToomDFSController.jumpState,relocateState,columnSetupState,h.referenceWord,h.zero]
  · simp [callResult,NLAToomDFSController.jumpState,relocateState,columnSetupState,h.residualWord,h.zero]
  · intro a ha; omega
  · intro a ha; rfl
  · intro i hi
    change (columnSetupState initial).indices i = initial.indices i
    simp only [columnSetupState,Function.update_apply]
    split_ifs <;> omega
  · intro i hi; rfl

theorem read_source (n source output reference residual frontier j k : ℕ)
    (initial s : MachineState)
    (h : Invariant n source output reference residual frontier j k initial s)
    (hk : k < n) (hj : j < n) :
    s.memory (s.indices 92020) = initial.memory (source+2*(k*n+j)) ∧
      s.memory (s.indices 92020+1) = initial.memory (source+2*(k*n+j)+1) := by
  have hb := matrix_word_in_prefix n source output k j h.source_span hk hj
  have hu : output ≤ reference := by rw [h.reference_eq]; omega
  rw [h.sourcePointer]
  exact ⟨h.memory _ (Or.inl (by omega)),h.memory _ (Or.inl (by omega))⟩

theorem round_memory (n source output reference residual frontier j k : ℕ)
    (initial s : MachineState)
    (h : Invariant n source output reference residual frontier j k initial s)
    (hk : k < n) :
    ∀ a,a < reference ∨ frontier ≤ a → (columnRoundState s).memory a = initial.memory a := by
  intro a ha
  have hr := h.residual_eq
  have hf := h.frontier_eq
  have he : a ≠ s.indices 92021 := by rw [h.referencePointer]; omega
  have ho : a ≠ s.indices 92021+1 := by rw [h.referencePointer]; omega
  have he' : a ≠ s.indices 92022 := by rw [h.residualPointer]; omega
  have ho' : a ≠ s.indices 92022+1 := by rw [h.residualPointer]; omega
  simpa [columnRoundState,he,ho,he',ho'] using h.memory a ha

theorem round_words (n source output reference residual frontier j k : ℕ)
    (initial s : MachineState)
    (h : Invariant n source output reference residual frontier j k initial s)
    (hk : k < n) (hj : j < n) :
    ∀ a,a < k+1 →
      (columnRoundState s).memory (reference+2*a) = initial.memory (source+2*(a*n+j)) ∧
      (columnRoundState s).memory (reference+2*a+1) = initial.memory (source+2*(a*n+j)+1) ∧
      (columnRoundState s).memory (residual+2*a) = initial.memory (source+2*(a*n+j)) ∧
      (columnRoundState s).memory (residual+2*a+1) = initial.memory (source+2*(a*n+j)+1) := by
  intro a ha
  have hr := h.residual_eq
  rcases read_source _ _ _ _ _ _ _ _ initial s h hk hj with ⟨hRe,hIm⟩
  by_cases hak : a = k
  · subst a
    simp [columnRoundState,h.referencePointer,h.residualPointer,hRe,hIm,
      Function.update_apply,show reference+2*k ≠ residual+2*k by omega,
      show reference+2*k ≠ residual+2*k+1 by omega,
      show reference+2*k+1 ≠ residual+2*k by omega,
      show reference+2*k+1 ≠ residual+2*k+1 by omega]
  · have hal : a < k := by omega
    have h0 := (h.words a hal).1
    have h1 := (h.words a hal).2.1
    have h2 := (h.words a hal).2.2.1
    have h3 := (h.words a hal).2.2.2
    simpa [columnRoundState,h.referencePointer,h.residualPointer,Function.update_apply,hak,
      show reference+2*a ≠ reference+2*k by omega,
      show reference+2*a ≠ reference+2*k+1 by omega,
      show reference+2*a+1 ≠ reference+2*k by omega,
      show reference+2*a+1 ≠ reference+2*k+1 by omega,
      show residual+2*a ≠ residual+2*k by omega,
      show residual+2*a ≠ residual+2*k+1 by omega,
      show residual+2*a+1 ≠ residual+2*k by omega,
      show residual+2*a+1 ≠ residual+2*k+1 by omega,
      show reference+2*a ≠ residual+2*k by omega,
      show reference+2*a ≠ residual+2*k+1 by omega,
      show reference+2*a+1 ≠ residual+2*k by omega,
      show reference+2*a+1 ≠ residual+2*k+1 by omega,
      show residual+2*a ≠ reference+2*k by omega,
      show residual+2*a ≠ reference+2*k+1 by omega,
      show residual+2*a+1 ≠ reference+2*k by omega,
      show residual+2*a+1 ≠ reference+2*k+1 by omega] using ⟨h0,h1,h2,h3⟩

theorem round_invariant (n source output reference residual frontier j k : ℕ)
    (initial s : MachineState)
    (h : Invariant n source output reference residual frontier j k initial s)
    (hk : k < n) (hj : j < n) :
    Invariant n source output reference residual frontier j (k+1) initial
      (callResult 4 3 (columnRoundState {s with pc:=address 4})) := by
  have hp := h.toParameters.pc_transfer (address 4)
  refine ⟨(round_parameters _ _ _ _ _ _ _ hp).call_transfer 4 3,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [callResult,NLAToomDFSController.jumpState,relocateState,columnRoundState,h.one,h.counter]
  · change (columnRoundState s).indices 92020 = _
    simp only [columnRoundState,Function.update_apply]
    norm_num
    rw [h.sourcePointer,h.stride]
    ring
  · simp [callResult,NLAToomDFSController.jumpState,relocateState,columnRoundState,h.referencePointer]
    omega
  · simp [callResult,NLAToomDFSController.jumpState,relocateState,columnRoundState,h.residualPointer]
    omega
  · exact round_words _ _ _ _ _ _ _ _ initial s h hk hj
  · exact round_memory _ _ _ _ _ _ _ _ initial s h hk
  · intro i hi
    change (columnRoundState s).indices i = initial.indices i
    have he0 : i ≠ 92020 := by omega
    have he1 : i ≠ 92021 := by omega
    have he2 : i ≠ 92022 := by omega
    have he3 : i ≠ 92023 := by omega
    simpa [columnRoundState,he0,he1,he2,he3] using h.indices i hi
  · intro i hi
    change (columnRoundState s).registers i = initial.registers i
    have he0 : i ≠ 180 := by omega
    have he1 : i ≠ 181 := by omega
    simpa [columnRoundState,he0,he1] using h.reals i hi

end NLARootSeedPhysicalGramGatherData
end
