module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetBoundedSizeWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootBatch.MomentEmbed

/-- Cost of extracting the stored head and widening the physically rectangular local banks. -/
theorem configured_price_bound (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    configuredPrice n m ≤ 252*n*m^2 := by
  obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le hn
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le hm
  unfold configuredPrice gramTargetPrice
  ring_nf
  omega

theorem positive_embedding_and_overhead (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    2*configuredPrice n m+417 ≤ 2029*n*m^2 := by
  have cfg:=configured_price_bound n m hn hm
  have unit : 1 ≤ n*m^2 := by
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  ring_nf at cfg unit ⊢
  omega

theorem zero_embedding_and_overhead (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    32*n+2*configuredPrice n 1+100 ≤ 2029*n*m^2 := by
  have cfg:=configured_price_bound n 1 hn (by decide)
  have one : 1 ≤ m^2 := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have grow : n ≤ n*m^2 := by simpa using Nat.mul_le_mul_left n one
  simp at cfg
  ring_nf at grow cfg ⊢
  omega
end NLARootBatch.LocalTarget
end
