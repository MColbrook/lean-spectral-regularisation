module

/- Static index-register write bounds for the fixed controller. Closed `decide`
    proofs inspect finite opcode syntax only; they never execute real inputs. -/
public import SpectralRegularisation.Implementation.ToomDFSLevelWork

@[expose] public section

noncomputable section
namespace NLAToomDFSIndexFrame
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAToomDFSController

def indexSafe (bound : ℕ) (instruction : Instruction) : Bool :=
  match instruction.indexDestination with
  | none => true
  | some r => decide (r < bound)

theorem writes_append (p q : Program) (bound : ℕ) :
    programIndexWritesBelow (p++q) bound ↔
      programIndexWritesBelow p bound ∧ programIndexWritesBelow q bound := by
  simp [programIndexWritesBelow,List.all_append,Bool.and_eq_true]

theorem relocated_safe (offset bound : ℕ) (stop instruction : Instruction)
    (hStop : indexSafe bound stop = true) :
    indexSafe bound (relocateInstruction offset stop instruction) = indexSafe bound instruction := by
  cases instruction <;> first | rfl | exact hStop

theorem writes_relocated (p : Program) (offset bound : ℕ) (stop : Instruction)
    (hStop : indexSafe bound stop = true) :
    programIndexWritesBelow (p.map (relocateInstruction offset stop)) bound ↔
      programIndexWritesBelow p bound := by
  change (p.map (relocateInstruction offset stop)).all (indexSafe bound) = true ↔
    p.all (indexSafe bound) = true
  simp only [List.all_map,Function.comp_def,relocated_safe offset bound stop _ hStop]

theorem writes_embed (before kernel after : Program) (stop : Instruction) (bound : ℕ)
    (hBefore : programIndexWritesBelow before bound) (hKernel : programIndexWritesBelow kernel bound)
    (hAfter : programIndexWritesBelow after bound) (hStop : indexSafe bound stop = true) :
    programIndexWritesBelow (embedProgram before kernel after stop) bound := by
  unfold embedProgram
  simp only [writes_append,writes_relocated kernel before.length bound stop hStop]
  exact ⟨⟨hBefore,hKernel⟩,hAfter⟩

theorem assignment_safe (bound next : ℕ) (a : Assignment) :
    indexSafe bound (instruction a next) = decide (destination a < bound) := by
  cases a <;> rfl

theorem writes_code (assignments : List Assignment) (start bound : ℕ)
    (hDest : ∀ a ∈ assignments, destination a < bound) :
    programIndexWritesBelow (code assignments start) bound := by
  change (code assignments start).all (indexSafe bound) = true
  induction assignments generalizing start with
  | nil => rfl
  | cons a rest ih =>
    simp only [code,List.all_cons,assignment_safe,Bool.and_eq_true]
    exact ⟨by simpa only [decide_eq_true_eq] using hDest a (by simp),
      ih (start+1) (by intro v hv;exact hDest v (by simp [hv]))⟩

theorem writes_program (assignments : List Assignment) (bound : ℕ)
    (hDest : ∀ a ∈ assignments, destination a < bound) :
    programIndexWritesBelow (program assignments) bound := by
  rw [program,writes_append]
  exact ⟨writes_code assignments 0 bound hDest,rfl⟩

theorem writes_call (k b next : ℕ) (kernel : Program)
    (hKernel : programIndexWritesBelow kernel 1004) :
    programIndexWritesBelow (call k b next kernel) 1004 := by
  exact (writes_relocated kernel (address k b) 1004 (.copy 0 0 (address k next)) rfl).mpr hKernel

theorem writes_point : programIndexWritesBelow NLAToomEvaluatePoint.pointProgram 1004 := by
  unfold programIndexWritesBelow
  decide

theorem writes_point_call (j start : ℕ) :
    programIndexWritesBelow (NLAToomAllPoints.pointCallCode j start) 1004 := by
  unfold NLAToomAllPoints.pointCallCode
  rw [writes_append]
  constructor
  · apply (writes_relocated _ _ _ _ rfl).mpr
    unfold programIndexWritesBelow
    simp [NLAToomAllPoints.setupProgram,Instruction.indexDestination]
  · exact (writes_relocated _ _ _ _ rfl).mpr writes_point

theorem writes_all_code (count j start : ℕ) :
    programIndexWritesBelow (NLAToomAllPoints.allCode count j start) 1004 := by
  induction count generalizing j start with
  | zero => rfl
  | succ count ih =>
    rw [NLAToomAllPoints.allCode,writes_append]
    exact ⟨writes_point_call j start,ih (j+1) (start+61)⟩

theorem writes_all_points (N : ℕ) :
    programIndexWritesBelow (NLAToomAllPoints.allPointsProgram N) 1004 := by
  rw [NLAToomAllPoints.allPointsProgram,writes_append]
  exact ⟨writes_all_code N 0 0,rfl⟩

theorem writes_prepared_evaluation (k : ℕ) (second : Bool) :
    programIndexWritesBelow (NLAToomPreparedEvaluation.preparedEvaluationProgram k second) 1004 := by
  apply writes_embed
  · apply writes_code
    cases second <;> simp [NLAToomPreparedEvaluation.setupAssignments,destination]
  · exact writes_all_points _
  · rfl
  · rfl

theorem writes_interpolation_call {N : ℕ} (i j : Fin N) (start : ℕ) :
    programIndexWritesBelow (NLAToomInterpolationCall.interpolationCallCode i j start) 1004 := by
  unfold NLAToomInterpolationCall.interpolationCallCode
  rw [writes_append]
  constructor
  · apply (writes_relocated _ _ _ _ rfl).mpr
    unfold programIndexWritesBelow
    simp [NLAToomInterpolationCall.interpolationSetup,Instruction.indexDestination]
  · apply (writes_relocated _ _ _ _ rfl).mpr
    unfold programIndexWritesBelow
    decide

theorem writes_interpolation_code {N : ℕ} (pairs : List (Fin N×Fin N)) (start : ℕ) :
    programIndexWritesBelow (NLAToomInterpolationStage.interpolationCode pairs start) 1004 := by
  induction pairs generalizing start with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨i,j⟩
    rw [NLAToomInterpolationStage.interpolationCode,writes_append]
    exact ⟨writes_interpolation_call i j start,ih (start+37)⟩

theorem writes_interpolation (k : ℕ) :
    programIndexWritesBelow (NLAToomInterpolationProgram.interpolationProgram k) 1004 := by
  unfold NLAToomInterpolationProgram.interpolationProgram NLAToomInterpolationProgram.interpolationPrefix
  simp only [writes_append]
  refine ⟨⟨?_,writes_interpolation_code _ _⟩,rfl⟩
  constructor
  · unfold programIndexWritesBelow
    simp [NLAToomInterpolationProgram.prepareProgram,Instruction.indexDestination]
  · apply (writes_relocated _ _ _ _ rfl).mpr
    unfold programIndexWritesBelow
    decide

theorem writes_block (k b : ℕ) (hb : b < 28) : programIndexWritesBelow (block k b) 1004 := by
  interval_cases b <;> simp only [block]
  · unfold programIndexWritesBelow
    simp [Instruction.indexDestination]
  · apply writes_call
    unfold programIndexWritesBelow
    simp [NLAFixedNaturalQuotient.quotientProgram,Instruction.indexDestination]
  · apply writes_call
    apply writes_program
    simp [NLAToomNodeLayout.layoutAssignments,destination]
  · apply writes_call
    exact writes_prepared_evaluation k false
  · apply writes_call
    exact writes_prepared_evaluation k true
  · rfl
  · apply writes_call
    apply writes_program
    simp [childCopyAssignments,destination]
  · apply writes_call
    unfold programIndexWritesBelow
    decide
  · apply writes_call
    apply writes_program
    simp [childCopyAssignments,destination]
  · apply writes_call
    unfold programIndexWritesBelow
    decide
  · apply writes_call
    unfold programIndexWritesBelow
    decide
  · apply writes_call
    apply writes_program
    simp [destination]
  · apply writes_call
    unfold programIndexWritesBelow
    decide
  · apply writes_call
    apply writes_program
    simp [activateAssignments,destination]
  · rfl
  · apply writes_call
    apply writes_program
    simp [returnAssignments,destination]
  · apply writes_call
    unfold programIndexWritesBelow
    decide
  · apply writes_call
    unfold programIndexWritesBelow
    decide
  · apply writes_call
    apply writes_program
    simp [restoreAssignments,destination]
  · apply writes_call
    apply writes_program
    simp [NLAToomNodeLayout.addressAssignments,NLAToomNodeLayout.layoutAssignments,destination]
  · apply writes_call
    apply writes_program
    simp [productCopyAssignments,destination]
  · apply writes_call
    unfold programIndexWritesBelow
    decide
  · apply writes_call
    apply writes_program
    simp [destination]
  · apply writes_call
    apply writes_program
    simp [interpolationAssignments,destination]
  · apply writes_call
    exact writes_interpolation k
  · apply writes_call
    apply writes_program
    simp [leafAssignments,destination]
  · apply writes_call
    unfold programIndexWritesBelow
    decide
  · rfl

theorem writes_controller (k : ℕ) : programIndexWritesBelow (controller k) 1004 := by
  unfold controller programIndexWritesBelow
  apply List.all_eq_true.mpr
  intro instruction hi
  obtain ⟨b,hb,hi⟩ := List.mem_flatMap.mp hi
  exact (List.all_eq_true.mp (writes_block k b (List.mem_range.mp hb))) instruction hi

/-- Wrapper pointer caches1004..1023 survive every actual controller trace. -/
theorem execute_preserves_wrapper_context (k steps : ℕ) (initial final : MachineState)
    (he : execute (controller k) steps initial = some final) :
    ∀ r, 1004 ≤ r → final.indices r = initial.indices r := by
  exact execute_keeps_large_indices (controller k) 1004 steps initial final (writes_controller k) he

end NLAToomDFSIndexFrame
