module

public import SpectralRegularisation.Implementation.PositiveInverseOutputOperationsWork
public import SpectralRegularisation.Implementation.PositiveInverseBlockAlgebraWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseOutputFold
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLAUniformPositiveInverseProgram NLAPositiveInverseLayout NLAPositiveInverseOperations
open NLAPositiveInverseOutputOperations NLAMatrixMemoryRefinement

abbrev OutputTerm := ℕ × Fin 2 × Fin 2 × ℚ

def foldSources (terms : List OutputTerm) : List Program :=
  terms.flatMap (fun t => outputAccumulateSources t.1 t.2.1.val t.2.2.1.val t.2.2.2)

def contribution (terms : List OutputTerm) (memory : ℕ → ℝ) (base n d : ℕ) (row column : Fin 2) :
    Matrix (Fin d) (Fin d) ℂ :=
  (terms.map (fun t => if row = t.2.1 ∧ column = t.2.2.1 then
    (((t.2.2.2:ℝ):ℂ) • readMatrix memory (slot base n t.1) d) else 0)).sum

theorem term_trace (n d stage base stack depth source : ℕ) (row column : Fin 2) (weight : ℚ)
    (hd : 1 ≤ d) (hn : n = 2*d) (hSource : 6 ≤ source) (s : MachineState)
    (h : Controls n d stage base stack depth s) :
    ∃ ticks final, ChainExecution (outputAccumulateSources source row.val column.val weight) s ticks final ∧
      ticks ≤ 60*(n*n+1) ∧ Controls n d stage base stack depth final ∧
      (∀ i j : Fin 2, readBlock final.memory (output base n) n d i.val j.val =
        readBlock s.memory (output base n) n d i.val j.val+
          (if i=row ∧ j=column then (((weight:ℝ):ℂ) • readMatrix s.memory (slot base n source) d) else 0)) ∧
      (∀ a, a < output base n ∨ output base n+2*n*n ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 1063 ≤ i → i ≠ 1072 → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks,final,he,ht,hFinal,hValue,hm,hi,hr⟩ := output_accumulate_trace n d stage base stack depth
    source row column weight hd hn hSource row.isLt column.isLt s h
  refine ⟨ticks,final,he,ht,hFinal,?_,?_,hi,hr⟩
  · intro i j
    by_cases hSame : i=row ∧ j=column
    · rcases hSame with ⟨rfl,rfl⟩
      simp only [and_self,ite_true]
      ext u v
      exact hValue u v
    · simp only [hSame,ite_false,add_zero]
      exact NLAMatrixOutputForms.readBlock_other_output_frame (output base n) hn s.memory final.memory
        i j row column (by tauto) hm
  · intro a ha
    apply hm a
    intro r hR
    rcases ha with ha|ha
    · exact Or.inl (by omega)
    · have hRowMul := Nat.mul_le_mul_right d row.isLt
      have hColumnMul := Nat.mul_le_mul_right d column.isLt
      have hGlobalRow : row.val*d+r+1 ≤ n := by nlinarith only [hRowMul,hn,hR]
      have hGlobalColumn : column.val*d+d ≤ n := by nlinarith only [hColumnMul,hn]
      have hRows := Nat.mul_le_mul_right n hGlobalRow
      exact Or.inr (by nlinarith only [ha,hRows,hGlobalColumn])

theorem fold_trace (n d stage base stack depth : ℕ) (terms : List OutputTerm)
    (hd : 1 ≤ d) (hn : n = 2*d) (hSources : ∀ t ∈ terms, 6 ≤ t.1)
    (s : MachineState) (h : Controls n d stage base stack depth s) :
    ∃ ticks final, ChainExecution (foldSources terms) s ticks final ∧
      ticks ≤ terms.length*60*(n*n+1) ∧ Controls n d stage base stack depth final ∧
      (∀ i j : Fin 2, readBlock final.memory (output base n) n d i.val j.val =
        readBlock s.memory (output base n) n d i.val j.val+contribution terms s.memory base n d i j) ∧
      (∀ a, a < output base n ∨ output base n+2*n*n ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 1063 ≤ i → i ≠ 1072 → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  induction terms generalizing s with
  | nil =>
    refine ⟨0,s,ChainExecution.nil s,by simp,h,?_,?_,?_,?_⟩
    · intro i j; simp [contribution]
    · intro a ha;rfl
    · intro i hi hs;rfl
    · intro i hi;rfl
  | cons term rest ih =>
    obtain ⟨t1,middle,hOne,ht1,hMiddle,hBlocks,hm1,hi1,hr1⟩ := term_trace n d stage base stack depth
      term.1 term.2.1 term.2.2.1 term.2.2.2 hd hn (hSources term (by simp)) s h
    obtain ⟨t2,final,hTail,ht2,hFinal,hTailBlocks,hm2,hi2,hr2⟩ := ih
      (by intro t ht;exact hSources t (by simp [ht])) middle hMiddle
    have hTermMatrices (t : OutputTerm) (ht : t ∈ rest) :
        readMatrix middle.memory (slot base n t.1) d = readMatrix s.memory (slot base n t.1) d := by
      apply NLAUniformMatrixSchedulerTerms.readMatrix_after_frame middle.memory s.memory (slot base n t.1) d
        (output base n) (2*n*n) hm1
      have hSlot := slot_le base n 4 t.1 (by have hs := hSources t (by simp [ht]);omega)
      change slot base n 2+2*n*n ≤ slot base n t.1
      have hEnd : slot base n 2+2*n*n = slot base n 4 := by unfold slot;ring
      rw [hEnd]
      exact hSlot
    have hContrib (i j : Fin 2) : contribution rest middle.memory base n d i j =
        contribution rest s.memory base n d i j := by
      unfold contribution
      congr 1
      apply List.map_congr_left
      intro t ht
      rw [hTermMatrices t ht]
    refine ⟨t1+t2,final,?_,?_,hFinal,?_,?_,?_,?_⟩
    · simpa only [foldSources,List.flatMap_cons] using NLAMatrixLinearForms.chainExecution_append hOne hTail
    · simp only [List.length_cons]
      nlinarith only [ht1,ht2]
    · intro i j
      rw [hTailBlocks i j,hBlocks i j,hContrib]
      simp [contribution,add_assoc]
    · intro a ha;exact (hm2 a ha).trans (hm1 a ha)
    · intro i hi hs;exact (hi2 i hi hs).trans (hi1 i hi hs)
    · intro i hi;exact (hr2 i hi).trans (hr1 i hi)

def inverseTerms : List OutputTerm := [(12,0,0,1),(26,0,0,1),(22,0,1,-1),(24,1,0,-1),(20,1,1,1)]

theorem output_phase_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n d stage base stack depth : ℕ) (hd : 1 ≤ d) (hn : n = 2*d)
    (s : MachineState) (h : Controls n d stage base stack depth s) :
    ∃ ticks final, ChainExecution (sources scheme 13) s ticks final ∧ ticks ≤ 320*(n*n+1) ∧
      Controls n d stage base stack depth final ∧
      (∀ i j : Fin 2, readBlock final.memory (output base n) n d i.val j.val =
        contribution inverseTerms s.memory base n d i j) ∧
      (∀ a, a < output base n ∨ output base n+2*n*n ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 1063 ≤ i → i ≠ 1072 → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t1,zeroed,hZero,ht1,hZeroControls,hZeroMatrix,hm1,hi1,hr1⟩ := zero_output_trace n d stage base stack depth s h
  obtain ⟨t2,final,hFold,ht2,hFinal,hBlocks,hm2,hi2,hr2⟩ := fold_trace n d stage base stack depth inverseTerms hd hn
    (by simp [inverseTerms]) zeroed hZeroControls
  have hTermMatrices (t : OutputTerm) (ht : t ∈ inverseTerms) :
      readMatrix zeroed.memory (slot base n t.1) d = readMatrix s.memory (slot base n t.1) d := by
    apply NLAUniformMatrixSchedulerTerms.readMatrix_after_frame zeroed.memory s.memory (slot base n t.1) d
      (output base n) (2*n*n) hm1
    have hAll : ∀ term ∈ inverseTerms, 4 ≤ term.1 := by simp [inverseTerms]
    have hs : 4 ≤ t.1 := hAll t ht
    have hSlot := slot_le base n 4 t.1 hs
    change slot base n 2+2*n*n ≤ slot base n t.1
    have hEnd : slot base n 2+2*n*n = slot base n 4 := by unfold slot;ring
    rw [hEnd]
    exact hSlot
  have hContribution (i j : Fin 2) : contribution inverseTerms zeroed.memory base n d i j =
      contribution inverseTerms s.memory base n d i j := by
    unfold contribution
    congr 1
    apply List.map_congr_left
    intro t ht
    rw [hTermMatrices t ht]
  refine ⟨t1+t2,final,?_,?_,hFinal,?_,?_,?_,?_⟩
  · simpa [sources,foldSources,inverseTerms,List.append_assoc] using NLAMatrixLinearForms.chainExecution_append hZero hFold
  · have ht2' : t2 ≤ 300*(n*n+1) := by simpa [inverseTerms] using ht2
    omega
  · intro i j
    rw [hBlocks i j,hContribution]
    have hz : readBlock zeroed.memory (output base n) n d i.val j.val = 0 := by
      subst n
      ext u v
      rw [readBlock_parent,hZeroMatrix]
      rfl
    rw [hz,zero_add]
  · intro a ha;exact (hm2 a ha).trans (hm1 a ha)
  · intro i hi hs;exact (hi2 i hi hs).trans (hi1 i hi hs)
  · intro i hi;exact (hr2 i hi).trans (hr1 i (by omega))

end NLAPositiveInverseOutputFold
