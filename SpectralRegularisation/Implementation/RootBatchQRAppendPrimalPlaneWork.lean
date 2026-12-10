module

public import SpectralRegularisation.Implementation.RootBatchQRFinishPlaneWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
theorem added_word_inside (mem : ℕ→ℝ) (base N i : ℕ) (hi : i<N) (v : ℕ→ℝ) :
    addBlockPrefix mem base N v (base+i)=mem (base+i)+v i:=by simp [addBlockPrefix,hi]

/-- Appending the next rounded column uses a single scan of its N digits.
The same stored signed column and bias addresses support the next query. -/
theorem extend_primal_table (a : MachineState) (pc : a.pc=0) (N j bits : ℕ) (H : ℤ) (M : ℕ→ℕ→ℤ)
    (start : a.indices 178010=0) (dim : a.indices 178000=N) (unit : a.indices 178001=1) (next : a.indices 178003=j)
    (apart : a.indices 178002+N≤a.indices 178004 ∨ a.indices 178004+N≤a.indices 178002)
    (space : a.indices 178006+(j+1)≤a.indices 178004 ∨ a.indices 178004+N≤a.indices 178006)
    (old : Resident bits N j H M (a.indices 178006) (a.indices 178004) a.memory)
    (Hword : a.registers 178010=(H:ℝ)) (radix : a.registers 178011=((2^bits:ℕ):ℝ))
    (zero : a.registers 178016=0) (place : a.registers 178018=1)
    (digits : ∀ i<N,a.memory (a.indices 178002+i)=(M i j:ℝ)) :
    ∃ t f,execute (extendOnePlane false) t a=some f ∧ Halted (extendOnePlane false) f ∧ t≤13*N+4 ∧
      Resident bits N (j+1) H M (a.indices 178006) (a.indices 178004) f.memory ∧
      (∀ x,x≠a.indices 178006+j → (x<a.indices 178004 ∨ a.indices 178004+N≤x) → f.memory x=a.memory x) :=by
  obtain ⟨t,f,go,hf,time,mem,_,_⟩:=extend_one_plane a pc false N start dim unit apart
  have newcol : a.registers 178016+∑ i∈Finset.range N,qrTerm a false i=(preparePackedMatrix bits N (j+1) H M).columns j:=by
    rw [zero,zero_add];apply Finset.sum_congr rfl;intro i hi
    simp [qrTerm,rawShift,Hword,radix,place,digits i (Finset.mem_range.mp hi)]
  rw [next,newcol] at mem
  have preserved (x : ℕ) (away : x≠a.indices 178006+j) (out : x<a.indices 178004 ∨ a.indices 178004+N≤x) :
      f.memory x=a.memory x:=by rw [mem,Function.update_of_ne away,add_block_before _ _ _ _ _ out]
  refine ⟨t,f,go,hf,time,⟨?_,?_⟩,preserved⟩
  · intro k hk
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with eq|lt
    · subst k;rw [mem,Function.update_self]
    · rw [preserved _ (by omega) (by rcases space with lo|hi <;> omega),matrix_append_columns];exact old.columns k lt
  · intro i hi
    have ne : a.indices 178004+i≠a.indices 178006+j:=by rcases space with lo|up <;> omega
    rw [mem,Function.update_of_ne ne,added_word_inside _ _ _ _ hi,matrix_append_bias,old.biases i hi]
    simp [qrChange,rawShift,updateWeight,digits i hi,Hword,mul_comm]
end NLARootBatch.Packed
end
