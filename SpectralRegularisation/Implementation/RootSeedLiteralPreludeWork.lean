module

public import SpectralRegularisation.Implementation.RootManuscriptInitializationWork
public import SpectralRegularisation.Implementation.MatrixMemoryRefinementWork

@[expose] public section

/-! A literal ordinary prelude for Main's prescribed input state: matrix
words begin at2, delta is memory1 and dimension is already Nat0. The three
instructions supply the seed's raw A15 and REAL89 without prepared inputs. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedLiteralPrelude
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement

def preludeProgram : Program := [
  .indexLiteral 15 2 1,.indexLiteral 14 1 2,.read 89 14 3,.halt]

def prepared (s : MachineState) : MachineState :=
  {s with
    pc:=3,indices:=Function.update (Function.update s.indices 15 2) 14 1,
    registers:=Function.update s.registers 89 (s.memory 1)}

theorem prelude_correct (s : MachineState) (hp : s.pc=0) :
    execute preludeProgram 3 s=some (prepared s) ∧ Halted preludeProgram (prepared s) ∧
      (prepared s).pc=3 := by
  simp [preludeProgram,prepared,execute,step,hp,Halted]

theorem prepared_fields (s : MachineState) :
    (prepared s).indices 0=s.indices 0 ∧ (prepared s).indices 15=2 ∧
      (prepared s).registers 89=s.memory 1 ∧ (prepared s).memory=s.memory := by
  simp [prepared]

theorem prepared_frames (s : MachineState) :
    (∀ i,i≠14 → i≠15 → (prepared s).indices i=s.indices i) ∧
      (∀ i,i≠89 → (prepared s).registers i=s.registers i) := by
  constructor
  · intro i h14 h15
    simp [prepared,h14,h15]
  · intro i h89
    simp [prepared,h89]

theorem literal_inputs (n : ℕ) (A : CMatrix n) (delta : ℝ) :
    let s := prepared (initialState n A delta)
    s.indices 0=n ∧ s.indices 15=2 ∧ s.registers 89=delta ∧
      readMatrix s.memory (s.indices 15) n=A := by
  have h := prepared_fields (initialState n A delta)
  refine ⟨h.1.trans (by simp [initialState]),h.2.1,
    h.2.2.1.trans (NLARootManuscriptInitialization.initialState_memory_one n A delta),?_⟩
  change readMatrix (initialState n A delta).memory 2 n=A
  ext i j
  have hw := NLARootManuscriptInitialization.polynomial_readComplex_initialState A delta i j
  simpa only [readMatrix,NLAMatrixBlockGather.complexWord,NLAPolynomialDegree.readComplex,Nat.mul_comm] using hw

theorem literal_input_pointer_bound (n : ℕ) (A : CMatrix n) (delta : ℝ) (hn : 2 ≤ n) :
    (prepared (initialState n A delta)).indices 15 ≤ (n+1)^2 := by
  rw [(literal_inputs n A delta).2.1]
  nlinarith only [hn]

end NLARootSeedLiteralPrelude
end
