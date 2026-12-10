module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellFeaturesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
def splitTaylor {r s:ℕ}(a:Fin (r*s)):Fin r × Fin s:=by
  have hs:0<s:=by
    cases s with
    | zero => have bad:=a.isLt; simp at bad
    | succ t => omega
  exact (⟨a.val/s,(Nat.div_lt_iff_lt_mul hs).mpr a.isLt⟩,⟨a.val%s,Nat.mod_lt _ hs⟩)
theorem split_taylor_index {r s:ℕ}(a:Fin (r*s)):(splitTaylor a).1.val*s+(splitTaylor a).2.val=a.val:=by
  change a.val/s*s+a.val%s=a.val
  simpa only [Nat.mul_comm s (a.val/s),Nat.add_comm] using Nat.mod_add_div a.val s
end NLARootBatch.MomentGeometry
end
