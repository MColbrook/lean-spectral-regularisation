module

public import SpectralRegularisation.Implementation.RootBatchWidenConfiguredTablesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentEmbed
theorem EmbeddedTables.transport {n m C G H B S oldEnd newEnd:ℕ}{u v x y:ℕ→ℝ}
    (w:EmbeddedTables n m C G H B S u x)
    (c:C+2*(n*m)≤oldEnd)(g:G+2*(n*(m*m))≤oldEnd)(h:H+n≤oldEnd)
    (b:B+2*(n*(m+1))≤newEnd)(s:S+2*(n*((m+1)*(m+1)))≤newEnd)
    (old:∀ a,a<oldEnd → u a=v a)(fresh:∀ a,a<newEnd → y a=x a):
    EmbeddedTables n m C G H B S v y:=by
  constructor
  · intro i k hi hk
    have bound:i*(m+1)+k<n*(m+1):=by have:=last_row_within (m:=m+1) hi;omega
    apply (read_before fresh (by omega)).trans
    rw [w.coeff _ _ hi hk]
    cases k with
    | zero=>rfl
    | succ j=>apply read_before old;have e:=last_row_within (m:=m) hi;omega
  · intro i r j hi hr hj
    have inner:=last_row_within (m:=m+1) hr
    have total:=last_row_within (m:=(m+1)*(m+1)) hi
    apply (read_before fresh (by omega)).trans
    rw [w.gram _ _ _ hi hr hj]
    cases r with
    | zero=>cases j with
      | zero=>change ((u (H+i):ℝ):ℂ)=_;rw [old _ (by omega)];rfl
      | succ j=>rfl
    | succ r=>cases j with
      | zero=>rfl
      | succ j=>
        have inr:i*m+r<n*m:=by have:=last_row_within (m:=m) hi;omega
        have endr:=last_row_within (m:=m) inr
        rw [Nat.mul_assoc] at endr
        apply read_before old;omega
end NLARootBatch.MomentEmbed
end
