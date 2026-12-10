module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCachePairWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentComputedIntegerBankWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramMantissaParametersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 25000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Packed
theorem MeasuredTailGram.copy {n d p ptr:ℕ} {R:ℕ→ℕ→ℂ} {a f:MachineState}
    (src:MeasuredTailGram n d p R ptr a) (grow:a.indices 31≤f.indices 31)
    (old:∀ x,x<a.indices 31 → f.memory x=a.memory x):MeasuredTailGram n d p R ptr f:=by
  refine ⟨src.span.trans grow,?_⟩
  intro i j
  rw [gram_read_before old];exact src.entries i j
  let m:=tailOrder (n-d)
  have q:n-d≤m:=by dsimp [m,tailOrder];omega
  have upto:=Nat.mul_le_mul_right m (j.isLt.trans_le q);rw [Nat.succ_mul] at upto
  have ii:=i.isLt.trans_le q
  have cap:=src.span;change ptr+2*(m*m)≤a.indices 31 at cap
  change ptr+2*(j.val*m+i.val)+1<a.indices 31;omega

theorem IntegerGramBank.copy {n d p ptr:ℕ} {R:ℕ→ℕ→ℂ} {a f:MachineState}
    (src:IntegerGramBank n d p R ptr a) (grow:a.indices 31≤f.indices 31)
    (old:∀ x,x<a.indices 31 → f.memory x=a.memory x):IntegerGramBank n d p R ptr f:=by
  refine ⟨src.span.trans grow,?_⟩
  intro i j;obtain ⟨r,z,read,rest⟩:=src.entries i j
  refine ⟨r,z,?_,rest⟩;rw [gram_read_before old];exact read
  have up:=Nat.mul_le_mul_right (n-d) j.isLt;rw [Nat.succ_mul] at up
  have h:=i.isLt;have cap:=src.span;omega
end NLARootBatch.MomentConstruction
end
