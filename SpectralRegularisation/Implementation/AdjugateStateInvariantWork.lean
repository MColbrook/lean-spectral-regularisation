module

public import SpectralRegularisation.Implementation.AdjugateEntryWork

@[expose] public section

noncomputable section
namespace NLAAdjugateStateInvariant
open DeterministicSpectralRegularisation NLAAdjugateProgram NLAAdjugateCache NLAAdjugateLayout
open NLAAdjugateMinorAlgebra

structure InnerInvariant (k source output : ℕ) (initial : MachineState) (row col : ℕ) (s : MachineState) : Prop where
 static : StaticCache k source output s
 rowCounter : s.indices 54004=row
 colCounter : s.indices 54005=col
 cursor : s.indices 54013=output+2*(row*k+col)
 rowSign : s.registers 32=(-1:ℝ)^row
 colSign : s.registers 33=(-1:ℝ)^(row+col)
 zero : s.registers 34=0
 completed : ∀ i j : Fin k,(i.val<row ∨ (i.val=row ∧ j.val<col)) →
  readComplex s.memory output (i.val*k+j.val)=(matrixWords initial.memory source k).adjugate i j
 memoryFrame : ∀ x,x<output ∨ workspaceEnd k output ≤ x → s.memory x=initial.memory x
 indexFrame : ∀ i,54100 ≤ i → s.indices i=initial.indices i
 realFrame : ∀ i,40 ≤ i → s.registers i=initial.registers i

structure OuterInvariant (k source output : ℕ) (initial : MachineState) (row : ℕ) (s : MachineState) : Prop where
 static : StaticCache k source output s
 rowCounter : s.indices 54004=row
 cursor : s.indices 54013=output+2*(row*k)
 rowSign : s.registers 32=(-1:ℝ)^row
 zero : s.registers 34=0
 completed : ∀ i j : Fin k,i.val<row →
  readComplex s.memory output (i.val*k+j.val)=(matrixWords initial.memory source k).adjugate i j
 memoryFrame : ∀ x,x<output ∨ workspaceEnd k output ≤ x → s.memory x=initial.memory x
 indexFrame : ∀ i,54100 ≤ i → s.indices i=initial.indices i
 realFrame : ∀ i,40 ≤ i → s.registers i=initial.registers i

theorem matrixWords_of_prefix (k source output : ℕ) (original current : ℕ → ℝ)
 (hSep : source+2*k*k ≤ output) (h : ∀ x,x<output → current x=original x) :
 matrixWords current source k=matrixWords original source k := by
 ext i j
 have hEnd:=NLAAdjugateMinorInvariant.source_entry_before_output k source output i.val j.val i.isLt j.isLt hSep
 apply Complex.ext
 · exact h _ (by omega)
 · exact h _ hEnd

theorem index_left_of_lex (k row col : ℕ) (i j : Fin k)
 (h : i.val<row ∨ (i.val=row ∧ j.val<col)) : i.val*k+j.val<row*k+col := by
 rcases h with h|⟨h,hj⟩
 · have hm:=Nat.mul_le_mul_right k (show i.val+1 ≤ row by omega)
   nlinarith [j.isLt]
 · rw [h]
   omega

theorem entry_before_minor (k output : ℕ) (i j : Fin k) :
 output+2*(i.val*k+j.val)+1<minorBase k output := by
 have h:=NLAAdjugateMaximumAlgebra.matrix_index_lt k i j
 unfold minorBase
 nlinarith

theorem inner_pc (k source output row col pc : ℕ) (initial s : MachineState)
 (h : InnerInvariant k source output initial row col s) :
 InnerInvariant k source output initial row col {s with pc:=pc} := by
 exact ⟨NLAAdjugateStage.static_pc k source output pc s h.static,h.rowCounter,h.colCounter,h.cursor,
  h.rowSign,h.colSign,h.zero,h.completed,h.memoryFrame,h.indexFrame,h.realFrame⟩

theorem outer_pc (k source output row pc : ℕ) (initial s : MachineState)
 (h : OuterInvariant k source output initial row s) :
 OuterInvariant k source output initial row {s with pc:=pc} := by
 exact ⟨NLAAdjugateStage.static_pc k source output pc s h.static,h.rowCounter,h.cursor,
  h.rowSign,h.zero,h.completed,h.memoryFrame,h.indexFrame,h.realFrame⟩

end NLAAdjugateStateInvariant
end
