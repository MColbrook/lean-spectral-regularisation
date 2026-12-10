module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetDecodePriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
/-- A padded target consists of equally sized Taylor blocks, followed by one unresolved slot. -/
def localBlockSize (groups q b : ℕ) : ℕ := if b=groups then 1 else q
def localBlockStart (q b:ℕ):ℕ:=b*q
theorem local_block_partition {groups q:ℕ} (t:ℕ)(ht:t<groups*q+1):
    ∃ b j, b≤groups ∧ j<localBlockSize groups q b ∧ localBlockStart q b+j=t:=by
  by_cases last:t=groups*q
  · exact ⟨groups,0,le_rfl,by simp [localBlockSize],by simp [localBlockStart,last]⟩
  · have small:t<groups*q:=by omega
    have pos:0<q:=by by_contra! z;simp [Nat.eq_zero_of_le_zero z] at small
    have less:t/q<groups:=(Nat.div_lt_iff_lt_mul pos).mpr small
    refine ⟨t/q,t%q,less.le,?_,?_⟩
    · simp only [localBlockSize,if_neg less.ne];exact Nat.mod_lt _ pos
    · unfold localBlockStart;rw [Nat.mul_comm];exact Nat.div_add_mod t q
theorem local_block_separate {groups q a b j:ℕ}(a_lt:a<b)(b_cap:b≤groups)(within:j<localBlockSize groups q a):
    localBlockStart q a+j < localBlockStart q b:=by
  have other:a≠groups:=by omega
  simp only [localBlockSize,if_neg other] at within
  have inc:=Nat.mul_le_mul_right q (show a+1≤b by omega)
  rw [Nat.add_mul,Nat.one_mul] at inc;unfold localBlockStart;omega
theorem local_block_total (groups q:ℕ):
    (∑ b∈Finset.range (groups+1),localBlockSize groups q b)=groups*q+1:=by
  rw [Finset.sum_range_succ]
  have first:(∑ b∈Finset.range groups,localBlockSize groups q b)=∑ _b∈Finset.range groups,q:=by
    apply Finset.sum_congr rfl;intro b hb
    simp only [localBlockSize,if_neg (Finset.mem_range.mp hb).ne]
  rw [first];simp [localBlockSize]
end NLARootBatch.LocalTarget
end
