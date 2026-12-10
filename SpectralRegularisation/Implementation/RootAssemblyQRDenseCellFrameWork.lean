module

public import SpectralRegularisation.Implementation.RootAssemblyQRDensePairCopyWork
public import SpectralRegularisation.Implementation.RootAssemblyQRDenseBankStateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation

private theorem different_column {n k c i u:ℕ} (sep:c≠k) (rr:i<n) (bit:u≤1) (base:ℕ):
    denseStart base n c+2*i+u<denseStart base n k ∨ denseStart base n k+2*n≤denseStart base n c+2*i+u:=by
  rcases lt_or_gt_of_ne sep with h|h
  · left; have :=dense_earlier h base (n:=n);omega
  · right;have :=dense_earlier h base (n:=n);omega

theorem q_cell_frame {n k c row:ℕ} {s f:MachineState} (cop:CopiedFactors n k s f) (cc:c<n) (rr:row<n) (diff:c≠k)
    (sep:s.indices 178110+denseSize n≤s.indices 178111):
    bankEntry f 178110 n c row=bankEntry s 178110 n c row:=by
  have words (b:ℕ) (bit:b≤1):f.memory (s.indices 178110+denseOffset n c row+b)=s.memory (s.indices 178110+denseOffset n c row+b):=by
    rw [dense_word_address]
    apply cop.outside _ (different_column diff rr bit _)
    left
    have :=dense_column_end cc (s.indices 178110)
    have r:s.indices 178111≤denseStart (s.indices 178111) n k:=by simp [denseStart]
    omega
  unfold bankEntry
  rw [cop.high _ (by decide)]
  apply Complex.ext
  · exact words 0 (by decide)
  · exact words 1 le_rfl

theorem r_cell_frame {n k c row:ℕ} {s f:MachineState} (cop:CopiedFactors n k s f) (next:k<n) (rr:row<n)
    (outside:c≠k ∨ k<row) (sep:s.indices 178110+denseSize n≤s.indices 178111):
    bankEntry f 178111 n c row=bankEntry s 178111 n c row:=by
  have words (b:ℕ) (bit:b≤1):f.memory (s.indices 178111+denseOffset n c row+b)=s.memory (s.indices 178111+denseOffset n c row+b):=by
    rw [dense_word_address]
    apply cop.outside
    · right
      have :=dense_column_end next (s.indices 178110)
      have r:s.indices 178111≤denseStart (s.indices 178111) n c:=by simp [denseStart]
      omega
    · by_cases same:c=k
      · subst c
        have rows:k<row:=outside.resolve_left (by simp)
        right;omega
      · rcases different_column same rr bit (s.indices 178111) with a|a
        · exact Or.inl a
        · right;omega
  unfold bankEntry
  rw [cop.high _ (by decide)]
  apply Complex.ext
  · exact words 0 (by decide)
  · exact words 1 le_rfl

theorem q_cell_write {n k row:ℕ} {s f:MachineState} (cop:CopiedFactors n k s f) (rr:row<n):
    bankEntry f 178110 n k row=⟨s.memory (s.indices 107+2*row),s.memory (s.indices 107+2*row+1)⟩:=by
  unfold bankEntry
  rw [cop.high _ (by decide),dense_word_address]
  apply Complex.ext
  · exact cop.q _ (by omega)
  · simpa only [Nat.add_assoc] using cop.q (2*row+1) (by omega)

theorem r_cell_write {n k row:ℕ} {s f:MachineState} (cop:CopiedFactors n k s f) (rr:row<k+1):
    bankEntry f 178111 n k row=⟨s.memory (s.indices 109+2*row),s.memory (s.indices 109+2*row+1)⟩:=by
  unfold bankEntry
  rw [cop.high _ (by decide),dense_word_address]
  apply Complex.ext
  · exact cop.r _ (by omega)
  · simpa only [Nat.add_assoc] using cop.r (2*row+1) (by omega)
end NLARootMixedQR
end
