module

public import SpectralRegularisation.Implementation.RootSeedPhysicalGramStateWork

@[expose] public section

/-! The actual high-register allocation used by physical Gram--Schmidt.
The only input-layout hypothesis is that the ordinary matrix span ends
before the input frontier. All output and temporary spans are computed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPhysicalGramParameters
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootSeedPhysicalGramProgram NLARootSeedPhysicalGramState

def fixedIndices : List ℕ := [92000,92001,92002,92003,92004,92005,92007,92090,92091,92092]

structure Parameters (n source output reference residual frontier : ℕ) (s : MachineState) : Prop where
  count : s.indices 92000 = n
  input : s.indices 92001 = source
  outputWord : s.indices 92002 = output
  referenceWord : s.indices 92003 = reference
  residualWord : s.indices 92004 = residual
  frontierWord : s.indices 92005 = frontier
  stride : s.indices 92007 = 2*n
  zero : s.indices 92090 = 0
  one : s.indices 92091 = 1
  two : s.indices 92092 = 2
  reference_eq : reference = output+2*(n*n)
  residual_eq : residual = reference+2*n
  frontier_eq : frontier = residual+2*n
  source_span : source+2*(n*n) ≤ output

theorem Parameters.transfer {n source output reference residual frontier : ℕ}
    {s t : MachineState} (h : Parameters n source output reference residual frontier s)
    (hi : ∀ i,i ∈ fixedIndices → t.indices i = s.indices i) :
    Parameters n source output reference residual frontier t := by
  constructor
  · rw [hi 92000 (by simp [fixedIndices])]; exact h.count
  · rw [hi 92001 (by simp [fixedIndices])]; exact h.input
  · rw [hi 92002 (by simp [fixedIndices])]; exact h.outputWord
  · rw [hi 92003 (by simp [fixedIndices])]; exact h.referenceWord
  · rw [hi 92004 (by simp [fixedIndices])]; exact h.residualWord
  · rw [hi 92005 (by simp [fixedIndices])]; exact h.frontierWord
  · rw [hi 92007 (by simp [fixedIndices])]; exact h.stride
  · rw [hi 92090 (by simp [fixedIndices])]; exact h.zero
  · rw [hi 92091 (by simp [fixedIndices])]; exact h.one
  · rw [hi 92092 (by simp [fixedIndices])]; exact h.two
  · exact h.reference_eq
  · exact h.residual_eq
  · exact h.frontier_eq
  · exact h.source_span

theorem Parameters.pc_transfer {n source output reference residual frontier : ℕ}
    {s : MachineState} (h : Parameters n source output reference residual frontier s) (pc : ℕ) :
    Parameters n source output reference residual frontier {s with pc:=pc} :=
  h.transfer (fun _ _ => rfl)

theorem Parameters.call_transfer {n source output reference residual frontier : ℕ}
    {s : MachineState} (h : Parameters n source output reference residual frontier s) (b next : ℕ) :
    Parameters n source output reference residual frontier (callResult b next s) :=
  h.transfer (fun _ _ => rfl)

theorem save_parameters (n source output : ℕ) (initial : MachineState)
    (hn : initial.indices 0 = n) (hs : initial.indices 91060 = source)
    (ho : initial.indices 91070 = output) (hSpan : source+2*(n*n) ≤ output) :
    Parameters n source output (output+2*(n*n)) (output+2*(n*n)+2*n)
      (output+2*(n*n)+2*n+2*n) (run saveAssignments initial) := by
  rcases save_values initial with ⟨h0,h1,h2,h3,h4,h5,h7,h10,h90,h91,h92⟩
  constructor
  · exact h0.trans hn
  · exact h1.trans hs
  · exact h2.trans ho
  · simpa [hn,ho,Nat.mul_comm] using h3
  · simpa [hn,ho,Nat.mul_comm] using h4
  · simpa [hn,ho,Nat.mul_comm] using h5
  · simpa [hn,Nat.mul_comm] using h7
  · exact h90
  · exact h91
  · exact h92
  · rfl
  · rfl
  · rfl
  · exact hSpan

end NLARootSeedPhysicalGramParameters
end
