module

public import SpectralRegularisation.Implementation.AdjugateMinorRowWork

@[expose] public section

noncomputable section
namespace NLAAdjugateMinorInvariant
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAAdjugateMinorProgram NLAAdjugateMinorCache NLAAdjugateMinorStage
open NLAAdjugateMinorAlgebra NLAAdjugateMinorDomain

structure Invariant (k source output deletedRow deletedCol : ℕ)
 (initial : MachineState) (row : ℕ) (s : MachineState) : Prop where
 cached : Cached k source output deletedRow deletedCol row s
 completed : ∀ u<row,∀ v<k-1,
  readComplex s.memory output (u*(k-1)+v)=
   readComplex initial.memory source (skipIndex deletedRow u*k+skipIndex deletedCol v)
 memoryFrame : ∀ x,x<output ∨ output+2*(row*(k-1)) ≤ x → s.memory x=initial.memory x
 indexFrame : ∀ i,52100 ≤ i → s.indices i=initial.indices i
 realFrame : ∀ i,32 ≤ i → s.registers i=initial.registers i

theorem readComplex_shift (memory : ℕ → ℝ) (base offset index : ℕ) :
 readComplex memory (base+2*offset) index=readComplex memory base (offset+index) := by
 simp [readComplex,Nat.mul_add,Nat.add_assoc]

theorem source_entry_before_output (k source output i j : ℕ)
 (hi : i<k) (hj : j<k) (hSep : source+2*k*k ≤ output) :
 source+2*(i*k+j)+1<output := by
 have h:=Nat.mul_le_mul_right k (show i+1 ≤ k by omega)
 nlinarith

theorem previous_entry_before_row (p output u v row : ℕ)
 (hu : u<row) (hv : v<p) :
 output+2*(u*p+v)+1<output+2*(row*p) := by
 have h:=Nat.mul_le_mul_right p (show u+1 ≤ row by omega)
 nlinarith

theorem input_minor_words (k source output deletedRow deletedCol row : ℕ)
 (initial s : MachineState) (h : Invariant k source output deletedRow deletedCol initial row s)
 (hk : 0<k) (hdR : deletedRow<k) (hdC : deletedCol<k)
 (hSep : source+2*k*k ≤ output) (u v : ℕ) (hu : u<k-1) (hv : v<k-1) :
 readComplex s.memory source (skipIndex deletedRow u*k+skipIndex deletedCol v)=
 readComplex initial.memory source (skipIndex deletedRow u*k+skipIndex deletedCol v) := by
 have hR:=mapped_row_lt k deletedRow u hk hdR hu
 have hC:=mapped_row_lt k deletedCol v hk hdC hv
 have hEnd:=source_entry_before_output k source output _ _ hR hC hSep
 apply Complex.ext
 · exact h.memoryFrame _ (Or.inl (by omega))
 · exact h.memoryFrame _ (Or.inl hEnd)

theorem invariant_pc (k source output deletedRow deletedCol row pc : ℕ)
 (initial s : MachineState) (h : Invariant k source output deletedRow deletedCol initial row s) :
 Invariant k source output deletedRow deletedCol initial row {s with pc:=pc} := by
 exact ⟨cached_pc k source output deletedRow deletedCol row pc s h.cached,
  h.completed,h.memoryFrame,h.indexFrame,h.realFrame⟩

end NLAAdjugateMinorInvariant
end
