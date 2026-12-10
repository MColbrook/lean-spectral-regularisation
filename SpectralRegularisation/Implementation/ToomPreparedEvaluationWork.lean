module

/- Actual node-side setup followed by the checked fixed-node evaluation stage. -/
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.ToomAllPointsWork

@[expose] public section

noncomputable section

namespace NLAToomPreparedEvaluation

open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAToomAllPoints NLAToomStridedGather NLAFixedArityToom

def sourceIndex (second : Bool) : ℕ := if second then 62 else 1001
def outputIndex (second : Bool) : ℕ := if second then 72 else 71

def setupAssignments (k : ℕ) (second : Bool) : List Assignment := [
  .literal 7 0, .literal 0 k, .add 12 66 7, .add 17 74 7,
  .add 18 (sourceIndex second) 7, .add 20 66 7, .add 32 (outputIndex second) 7]

theorem setupAssignments_length (k : ℕ) (second : Bool) :
    (setupAssignments k second).length = 7 := rfl

theorem setup_values (k : ℕ) (second : Bool) (s : MachineState) :
    (run (setupAssignments k second) s).indices 0 = k ∧
    (run (setupAssignments k second) s).indices 12 = s.indices 66 ∧
    (run (setupAssignments k second) s).indices 17 = s.indices 74 ∧
    (run (setupAssignments k second) s).indices 18 = s.indices (sourceIndex second) ∧
    (run (setupAssignments k second) s).indices 20 = s.indices 66 ∧
    (run (setupAssignments k second) s).indices 32 = s.indices (outputIndex second) := by
  cases second <;> simp [setupAssignments, sourceIndex, outputIndex, run,
    applyAssignment, destination, value]

theorem setup_index_frame (k : ℕ) (second : Bool) (s : MachineState) (r : ℕ) (hr : 38 ≤ r) :
    (run (setupAssignments k second) s).indices r = s.indices r := by
  apply run_index_outside
  intro a ha
  have h : destination a < 38 := by
    simpa only [setupAssignments, List.mem_cons, List.mem_singleton,
      forall_eq_or_imp, forall_eq, destination] using
      (show ∀ a ∈ setupAssignments k second, destination a < 38 by simp [setupAssignments, destination]) a ha
  omega

def preparedEvaluationProgram (k : ℕ) (second : Bool) : Program :=
  embedProgram (code (setupAssignments k second) 0) (allPointsProgram (2*k-1)) [] .halt

theorem preparedEvaluationProgram_length (k : ℕ) (second : Bool) :
    (preparedEvaluationProgram k second).length = 61*(2*k-1)+8 := by
  simp [preparedEvaluationProgram, embedProgram, allPointsProgram_length, code_length,
    setupAssignments_length]
  omega

/-- Input dimension/pointers in persistent registers are sufficient: all seven
    kernel parameters are derived by charged ordinary index instructions. -/
theorem preparedEvaluationProgram_correct (k d : ℕ) (second : Bool) (p : Polynomial ℂ)
    (base temporary output : ℕ) (s : MachineState) (hpc : s.pc = 0)
    (hD : s.indices 66 = d) (hSource : s.indices (sourceIndex second) = base)
    (hTemporary : s.indices 74 = temporary) (hOutput : s.indices (outputIndex second) = output)
    (hInput : ∀ i < k*d, complexWord s.memory base i = p.coeff i)
    (hTempSource : temporary + 2*k ≤ base ∨ base + 2*(k*d+d) ≤ temporary)
    (hOutSource : output + 2*d*(2*k-1) ≤ base ∨ base + 2*(k*d) ≤ output)
    (hOutTemp : output + 2*d*(2*k-1) ≤ temporary ∨ temporary + 2*k ≤ output) :
    ∃ steps final, execute (preparedEvaluationProgram k second) steps s = some final ∧
      Halted (preparedEvaluationProgram k second) final ∧ final.pc = 7+61*(2*k-1) ∧
      (∀ j < 2*k-1, ∀ t < d, complexWord final.memory (output+2*d*j) t =
        (blockEvaluation (j : ℂ) (fun a : Fin k => chunk p d a.val)).coeff t) ∧
      (∀ i < k*d, complexWord final.memory base i = p.coeff i) ∧
      (∀ address, (address < temporary ∨ temporary+2*k ≤ address) →
        (address < output ∨ output+2*d*(2*k-1) ≤ address) → final.memory address = s.memory address) ∧
      (∀ r, 38 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 10 ≤ r → final.registers r = s.registers r) ∧
      steps ≤ 7+(2*k-1)*(d*(25*k+26)+13) := by
  let setupBefore := code (setupAssignments k second) 0
  let prepared := run (setupAssignments k second) s
  have hLength : setupBefore.length = 7 := by simp [setupBefore, code_length, setupAssignments_length]
  have hp : prepared.pc = setupBefore.length := by
    simp [prepared, run_pc, hpc, hLength, setupBefore, code_length, setupAssignments_length]
  obtain ⟨h0,h12,h17,h18,h20,h32⟩ := setup_values k second s
  have hm : prepared.memory = s.memory := run_memory _ _
  have hv : prepared.registers = s.registers := run_reals _ _
  obtain ⟨steps, final, he, hh, hFinalPC, hw, hInputFinal, hf, _, _, _, _, _, _, hi, hr, ht⟩ :=
    allPointsProgram_in_caller setupBefore [] .halt (2*k-1) p k d base temporary output prepared hp
      h0 (h12.trans hD) (h17.trans hTemporary) (h18.trans hSource) (h32.trans hOutput)
      (h20.trans hD) (by simpa only [hm] using hInput) hTempSource hOutSource hOutTemp
  have hSetup := code_execute (setupAssignments k second) []
    ((allPointsProgram (2*k-1)).map (relocateInstruction setupBefore.length .halt)) s hpc
  have hPrepTrace : execute (preparedEvaluationProgram k second) 7 s = some prepared := by
    simpa [preparedEvaluationProgram, embedProgram, setupBefore, prepared, setupAssignments_length] using hSetup
  refine ⟨7+steps, final, ?_, hh, by simpa [hLength] using hFinalPC,
    hw, hInputFinal, ?_, ?_, ?_, by omega⟩
  · rw [execute_add, hPrepTrace, Option.bind_some]
    exact he
  · intro address hT hO
    exact (hf address hT hO).trans (congrFun hm address)
  · intro r hR
    exact (hi r (by omega)).trans (setup_index_frame k second s r hR)
  · intro r hR
    exact (hr r hR).trans (congrFun hv r)

end NLAToomPreparedEvaluation
