module

public import SpectralRegularisation.Implementation.AdjugateMinorAlgebraWork

@[expose] public section

namespace NLAAdjugateMinorWordFrame
open DeterministicSpectralRegularisation NLAAdjugateMinorAlgebra

theorem copy_memory_eq (original final : ℕ → ℝ) (source output count : ℕ)
 (hc : ∀ j<count,final (output+j)=original (source+j))
 (hf : ∀ x,x<output ∨ output+count ≤ x → final x=original x) :
 final=memoryBlockWrite original output count (fun j=>original (source+j)) := by
 funext x
 by_cases h : output ≤ x ∧ x<output+count
 · have hx : x=output+(x-output) := by omega
   have he:=hc (x-output) (by omega)
   rw [←hx] at he
   simpa [memoryBlockWrite,h] using he
 · have he:=hf x (by omega)
   simpa [memoryBlockWrite,h] using he

theorem deleted_column_words (original middle final : ℕ → ℝ)
 (p deleted source output : ℕ) (hd : deleted ≤ p)
 (hs : source+2*(p+1) ≤ output)
 (hc1 : ∀ q<2*deleted,middle (output+q)=original (source+q))
 (hf1 : ∀ x,x<output ∨ output+2*deleted ≤ x → middle x=original x)
 (hc2 : ∀ q<2*(p-deleted),final (output+2*deleted+q)=middle (source+2*(deleted+1)+q))
 (hf2 : ∀ x,x<output+2*deleted ∨ output+2*deleted+2*(p-deleted) ≤ x → final x=middle x)
 (j : ℕ) (hj : j<p) :
 readComplex final output j=readComplex original source (skipIndex deleted j) := by
 by_cases h : j<deleted
 · have h0:=hc1 (2*j) (by omega)
   have h1:=hc1 (2*j+1) (by omega)
   have f0:=hf2 (output+2*j) (Or.inl (by omega))
   have f1:=hf2 (output+2*j+1) (Or.inl (by omega))
   apply Complex.ext
   · simpa [readComplex,skipIndex,h] using f0.trans h0
   · simpa [readComplex,skipIndex,h,Nat.add_assoc] using f1.trans h1
 · have h0:=hc2 (2*(j-deleted)) (by omega)
   have h1:=hc2 (2*(j-deleted)+1) (by omega)
   have e0 : output+2*deleted+2*(j-deleted)=output+2*j := by omega
   have e1 : output+2*deleted+(2*(j-deleted)+1)=output+2*j+1 := by omega
   have e2 : source+2*(deleted+1)+2*(j-deleted)=source+2*(j+1) := by omega
   have e3 : source+2*(deleted+1)+(2*(j-deleted)+1)=source+2*(j+1)+1 := by omega
   rw [e0,e2] at h0
   rw [e1,e3] at h1
   have f0:=hf1 (source+2*(j+1)) (Or.inl (by omega))
   have f1:=hf1 (source+2*(j+1)+1) (Or.inl (by omega))
   apply Complex.ext
   · simpa [readComplex,skipIndex,h] using h0.trans f0
   · simpa [readComplex,skipIndex,h] using h1.trans f1

theorem deleted_column_frame (original middle final : ℕ → ℝ)
 (p deleted output : ℕ) (hd : deleted ≤ p)
 (hf1 : ∀ x,x<output ∨ output+2*deleted ≤ x → middle x=original x)
 (hf2 : ∀ x,x<output+2*deleted ∨ output+2*deleted+2*(p-deleted) ≤ x → final x=middle x) :
 ∀ x,x<output ∨ output+2*p ≤ x → final x=original x := by
 intro x hx
 exact (hf2 x (by omega)).trans (hf1 x (by omega))

end NLAAdjugateMinorWordFrame
