module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetBlockPartitionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
theorem local_target_gram_price (groups q decode:ℕ)(haveGroups:1≤groups)(positive:1≤q)(price:decode≤200*q):
    (∑ i∈Finset.range (groups+1),∑ j∈Finset.range (groups+1),
      ((localBlockSize groups q i)*(37*localBlockSize groups q j+8)+3+decode))
       ≤900*(groups*q+1)^2:=by
  let size:=localBlockSize groups q
  let total:=groups*q+1
  have sumSize:(∑ i∈Finset.range (groups+1),size i)=total:=local_block_total _ _
  have row (i:ℕ):(∑ j∈Finset.range (groups+1),(size i*(37*size j+8)+3+decode))=
      (size i*37)*total+(groups+1)*(size i*8+3+decode):=by
    have rewriteTerm (j:ℕ) : size i*(37*size j+8)+3+decode=size i*37*size j+(size i*8+3+decode):=by ring
    simp_rw [rewriteTerm]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,sumSize,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
  have exactFee:(∑ i∈Finset.range (groups+1),∑ j∈Finset.range (groups+1),(size i*(37*size j+8)+3+decode))=
      37*total^2+8*total*(groups+1)+(3+decode)*(groups+1)^2:=by
    simp_rw [row]
    simp only [Nat.mul_add,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,sumSize,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
    ring
  rw [exactFee]
  have g:groups≤groups*q:=by simpa using (Nat.mul_le_mul_left groups positive)
  have cap:groups+1≤total:=by dsimp [total];omega
  have s1:=Nat.mul_le_mul cap cap
  have s2:=Nat.mul_le_mul_left total cap
  have gcap:groups+1≤2*groups:=by omega
  have d:decode*(groups+1)^2≤800*total^2:=by
    have h0:=Nat.mul_le_mul gcap gcap
    have h1:=Nat.mul_le_mul price h0
    have q2:q≤q*q:=by simpa using (Nat.mul_le_mul_left q positive)
    have h2:=Nat.mul_le_mul_left (groups*groups) q2
    have h3:=Nat.mul_le_mul (show groups*q≤total by dsimp [total];omega) (show groups*q≤total by dsimp [total];omega)
    nlinarith
  change _≤900*total^2
  nlinarith
end NLARootBatch.LocalTarget
end

