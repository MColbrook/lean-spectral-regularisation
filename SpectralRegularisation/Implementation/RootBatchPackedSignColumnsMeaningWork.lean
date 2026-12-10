module

public import SpectralRegularisation.Implementation.RootBatchPackedSignColumnFoldWork
public import SpectralRegularisation.Implementation.RootBatchPackedSignDigitMeaningWork

@[expose] public section

/-! The physical signs read by the grouped-query prefix produce the
integer with carry-free radix digits of the signed matrix query. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

theorem packed_columns_execution (s : MachineState) (pc : s.pc=0) (bits rows n : ℕ)
    (H : ℤ) (M : ℕ→ℕ→ℤ) (σ : ℕ→ℤ) (dim : s.indices 131000=n) (bound : s.registers 131010=(H:ℝ))
    (columns : ∀ j<n,column s j=(preparePackedMatrix bits rows n H M).columns j)
    (inputs : ∀ j<n,sign s j=(σ j:ℝ))
    (nonneg : ∀ i<rows,∀ j<n,-H≤M i j) (sg : ∀ j<n,-H≤σ j) :
    ∃ f,execute gather (11*n+5) s=some f ∧ Halted gather f ∧
      f.registers 131004=(radixEncode (2^bits) rows (biasedDigit n H M σ):ℝ) ∧
      f.registers 131005=(∑ j∈Finset.range n,(σ j:ℝ)) ∧ s.memory=f.memory ∧
      (∀ i, (i < 131003 ∨ 131007 ≤ i) → f.indices i=s.indices i) ∧
      (∀ i, (i < 131004 ∨ 131009 ≤ i) → f.registers i=s.registers i) := by
  obtain ⟨f,ex,h,total,signs,mem,ix,reg⟩:=gather_correct s pc
  rw [dim] at ex total signs
  refine ⟨f,ex,h,?_,?_,mem,ix,reg⟩
  · rw [total]
    have eq:=prepared_product_eq bits rows n H M σ nonneg sg
    rw [packedProduct_eq_radixEncode] at eq
    calc
      _ = ∑ j∈Finset.range n,(preparePackedMatrix bits rows n H M).columns j * ((σ j:ℝ)+(H:ℝ)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hn:=Finset.mem_range.mp hj
        rw [term,columns j hn,inputs j hn,bound]
      _ = _ := by simpa only [preparePackedMatrix] using eq
  · rw [signs]
    exact Finset.sum_congr rfl (fun j hj=>inputs j (Finset.mem_range.mp hj))

end NLARootBatch.Packed
end
