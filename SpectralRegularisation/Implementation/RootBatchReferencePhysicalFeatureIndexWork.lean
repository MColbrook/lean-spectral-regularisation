module

public import SpectralRegularisation.Implementation.RootBatchReferenceGatherWindowWork
public import SpectralRegularisation.Implementation.RootBatchReferenceMeasuredPaddedQuadraticWork
public import SpectralRegularisation.Implementation.RootBatchReferenceUntouchedSingletonDiagonalWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
def stencilPosition (o : Offset 20) : Fin (listStencil 20).length :=
  Classical.choose (List.mem_iff_get.mp ((list_stencil 20).2.1 o))
theorem stencil_position_word (o:Offset 20) : (listStencil 20).get (stencilPosition o)=o :=
  Classical.choose_spec (List.mem_iff_get.mp ((list_stencil 20).2.1 o))
theorem stencil_position_bound (o:Offset 20) : (stencilPosition o).val<1681 := by
  have h: (listStencil 20).length=1681:=(list_stencil 20).2.2
  exact h ▸ (stencilPosition o).isLt
theorem stencil_position_injective : Function.Injective stencilPosition := by
  intro x y eq
  rw [←stencil_position_word x,←stencil_position_word y,eq]
theorem spatial_digit_bound {h H i w:ℕ}(a:h<H)(b:i<w):h*w+i<H*w:=by
  have high:=Nat.mul_le_mul_right w a
  change (h+1)*w≤H*w at high
  rw [Nat.add_mul,Nat.one_mul] at high
  omega
def localMomentWidth (T M s:ℕ):ℕ:=(T+1)*1681*(M*s)+1
def featureAddress {T r s:ℕ}(M:ℕ):FeatureIndex T r s→ℕ
  | .inl _=>(T+1)*1681*(M*s)
  | .inr (h,o,a,e)=>(h.val*1681+(stencilPosition o).val)*(M*s)+(a.val*s+e.val)
theorem feature_address_below {T r s M:ℕ}(le:r≤M)(f:FeatureIndex T r s):
    featureAddress M f<localMomentWidth T M s:=by
  rcases f with _|⟨h,o,a,e⟩
  · simp [featureAddress,localMomentWidth]
  · have p:=spatial_digit_bound h.isLt (stencil_position_bound o)
    have t:=spatial_digit_bound (a.isLt.trans_le le) e.isLt
    exact Nat.lt_succ_of_lt (spatial_digit_bound p t)
def physicalFeatureIndex {T r s M:ℕ}(le:r≤M)(f:FeatureIndex T r s):Fin (localMomentWidth T M s):=
  ⟨featureAddress M f,feature_address_below le f⟩
theorem physical_feature_injective {T r s M:ℕ}(le:r≤M):Function.Injective (@physicalFeatureIndex T r s M le):=by
  rintro (u|⟨h,o,a,e⟩) (v|⟨h',o',a',e'⟩) eq
  · rfl
  · have same:=congrArg Fin.val eq
    have limit:=spatial_digit_bound (spatial_digit_bound h'.isLt (stencil_position_bound o')) (spatial_digit_bound (a'.isLt.trans_le le) e'.isLt)
    change (T+1)*1681*(M*s)=_ at same
    change _<(T+1)*1681*(M*s) at limit
    exact False.elim (limit.ne same.symm)
  · have same:=congrArg Fin.val eq
    have limit:=spatial_digit_bound (spatial_digit_bound h.isLt (stencil_position_bound o)) (spatial_digit_bound (a.isLt.trans_le le) e.isLt)
    exact False.elim (limit.ne same)
  · have same:=congrArg Fin.val eq
    have digs:=word_digits (spatial_digit_bound (a.isLt.trans_le le) e.isLt) (spatial_digit_bound (a'.isLt.trans_le le) e'.isLt) same
    have outer:=word_digits (stencil_position_bound o) (stencil_position_bound o') digs.1
    have inner:=word_digits e.isLt e'.isLt digs.2
    have hh:h=h':=Fin.ext outer.1
    have oo:o=o':=stencil_position_injective (Fin.ext outer.2)
    have aa:a=a':=Fin.ext inner.1
    have ee:e=e':=Fin.ext inner.2
    cases hh;cases oo;cases aa;cases ee;rfl
end NLARootBatch.MomentGeometry
end
