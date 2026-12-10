module

public import SpectralRegularisation.Implementation.RootBatchQRFinishPlaneWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
/-- Append one row of the rounded conjugate transpose by adding its
digit at radix power j to each of the N extant packed columns. -/
theorem extend_adjoint_table (a : MachineState) (pc : a.pc=0) (N j bits : ℕ) (H : ℤ) (M : ℕ→ℕ→ℤ)
    (start : a.indices 178010=0) (dim : a.indices 178000=N) (unit : a.indices 178001=1) (next : a.indices 178003=j)
    (apart : a.indices 178002+N≤a.indices 178004 ∨ a.indices 178004+N≤a.indices 178002)
    (space : a.indices 178006+(j+1)≤a.indices 178004 ∨ a.indices 178004+N≤a.indices 178006)
    (old : Resident bits j N H M (a.indices 178004) (a.indices 178006) a.memory)
    (Hword : a.registers 178010=(H:ℝ)) (power : a.registers 178012=((2^bits:ℕ):ℝ)^j)
    (zero : a.registers 178016=0) (digits : ∀ i<N,a.memory (a.indices 178002+i)=(M j i:ℝ)) :
    ∃ t f,execute (extendOnePlane true) t a=some f ∧ Halted (extendOnePlane true) f ∧ t≤13*N+4 ∧
      Resident bits (j+1) N H M (a.indices 178004) (a.indices 178006) f.memory ∧
      (∀ x,x≠a.indices 178006+j → (x<a.indices 178004 ∨ a.indices 178004+N≤x) → f.memory x=a.memory x) :=by
  obtain ⟨t,f,go,hf,time,mem,_,_⟩:=extend_one_plane a pc true N start dim unit apart
  have newbias : a.registers 178016+∑ i∈Finset.range N,qrTerm a true i=(preparePackedMatrix bits (j+1) N H M).rowBias j:=by
    rw [zero,zero_add,row_bias_as_sum];apply Finset.sum_congr rfl;intro i hi
    simp [qrTerm,rawShift,Hword,digits i (Finset.mem_range.mp hi),mul_comm]
  rw [next,newbias] at mem
  have preserved (x : ℕ) (away : x≠a.indices 178006+j) (out : x<a.indices 178004 ∨ a.indices 178004+N≤x) :
      f.memory x=a.memory x:=by rw [mem,Function.update_of_ne away,add_block_before _ _ _ _ _ out]
  refine ⟨t,f,go,hf,time,⟨?_,?_⟩,preserved⟩
  · intro i hi
    have ne : a.indices 178004+i≠a.indices 178006+j:=by rcases space with lo|up <;> omega
    rw [mem,Function.update_of_ne ne,matrix_append_row_digit]
    simp [addBlockPrefix,hi,old.columns i hi,qrChange,rawShift,updateWeight,digits i hi,Hword,power]
  · intro k hk
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with eq|lt
    · subst k;rw [mem,Function.update_self]
    · rw [preserved _ (by omega) (by rcases space with lo|hi <;> omega),matrix_append_row_bias];exact old.biases k lt
end NLARootBatch.Packed
end
