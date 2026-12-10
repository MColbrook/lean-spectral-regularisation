module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetBoundedSizeWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootBatch.MomentGeometry NLARootBatch.MomentEmbed

/-- A single polynomial address bound covers the initial low-factor work,
both retained moment atlases, both local rectangular banks, and their widening. -/
theorem measured_workspace_polynomial (n k T s M : ℕ) (hk:k≤n) :
    let U:=(T+1)*(n+1)*(M+1)*(s+1)
    400*(n+1)^2+measuredSourceAllocation n k T s M ≤ 50000000*U^3 := by
  intro U
  have one:1≤U:=by dsimp only [U];exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hn:n+1≤U:=by
    calc n+1 = 1*(n+1)*1*1:=by ring
         _ ≤ U:=by dsimp only [U];gcongr <;> omega
  have ht:T+1≤U:=by
    calc T+1 = (T+1)*1*1*1:=by ring
         _ ≤ U:=by dsimp only [U];gcongr <;> omega
  have msmall:(T+1)*M*s≤U:=by
    calc (T+1)*M*s=(T+1)*1*M*s:=by ring
         _ ≤ U:=by dsimp only [U];gcongr <;> omega
  have prod:M*s+1≤(M+1)*(s+1):=by ring_nf;omega
  have unit:atlasWorkUnits T k (M*s)≤U:=by
    unfold atlasWorkUnits
    calc (T+1)*(k+1)*(M*s+1)≤(T+1)*(n+1)*((M+1)*(s+1)):=by gcongr <;> omega
         _ = U:=by dsimp only [U];ring
  let m:=queryWidth T M s
  have width:m≤1682*U:=by
    have form : m=1681*((T+1)*M*s)+1:=by dsimp only [m,queryWidth];ring
    rw [form];omega
  have nsmall:n≤U:=by omega
  have growthU : U ≤ U^2 := by simpa [pow_two] using Nat.mul_le_mul_left U one
  have growthSq : U^2≤U^3:=Nat.pow_le_pow_right (by omega) (by decide)
  unfold measuredSourceAllocation targetStorageAdded
  change 400*(n+1)^2+(52*(atlasWorkUnits T k (M*s))^2+2*(2*(n*m)+2*(n*m*m)+n*(2*(T+1)+4*((T+1)*1681)+3))+4*(n*(m+1))+4*(n*((m+1)*(m+1)))+8*n)≤_
  calc _ ≤ 400*U^2+(52*U^2+2*(2*(U*(1682*U))+2*(U*(1682*U)*(1682*U))+U*(2*U+4*(U*1681)+3))+4*(U*(1682*U+1))+4*(U*((1682*U+1)*(1682*U+1)))+8*U):=by gcongr
       _ ≤ _:=by ring_nf at growthU growthSq ⊢;omega
end NLARootBatch.LocalTarget
end
