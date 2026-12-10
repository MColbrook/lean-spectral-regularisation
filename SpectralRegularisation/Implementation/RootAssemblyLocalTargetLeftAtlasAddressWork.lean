module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetWorkspaceEnvelopeWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootBatch.MomentGeometry NLARootBatch.MomentEmbed

theorem second_atlas_address_bound (B n k T s r l : ℕ) (hk:k≤n) :
    let M:=max r l
    let m:=queryWidth T M s
    let U:=(T+1)*(n+1)*(M+1)*(s+1)
    B+400*(n+1)^2+26*(atlasWorkUnits T k (r*s))^2+targetStorageAdded n T m ≤ B+50000000*U^3 := by
  intro M m U
  have limit:=measured_workspace_polynomial n k T s M hk
  have usmall:=Nat.pow_le_pow_left (atlas_units_mono (T:=T) (k:=k) (s:=s) (Nat.le_max_left r l)) 2
  change (atlasWorkUnits T k (r*s))^2 ≤ (atlasWorkUnits T k (M*s))^2 at usmall
  change 400*(n+1)^2+(52*(atlasWorkUnits T k (M*s))^2+2*targetStorageAdded n T m+4*(n*(m+1))+4*(n*((m+1)*(m+1)))+8*n)≤50000000*U^3 at limit
  omega

theorem second_atlas_address_digits (B n k T s r l : ℕ) (hk:k≤n) :
    let M:=max r l
    let U:=(T+1)*(n+1)*(M+1)*(s+1)
    Nat.clog 2 (B+400*(n+1)^2+26*(atlasWorkUnits T k (r*s))^2+targetStorageAdded n T (queryWidth T M s)+1) ≤ Nat.clog 2 (B+50000000*U^3+1) := by
  intro M U
  exact Nat.clog_mono_right 2 (Nat.add_le_add_right (second_atlas_address_bound B n k T s r l hk) 1)
end NLARootBatch.LocalTarget
end
