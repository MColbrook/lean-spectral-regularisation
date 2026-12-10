module

public import SpectralRegularisation.Implementation.RootAssemblyMixedFrozenMarkerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MixedReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootReferenceContinuation NLARootRecurrentSelector NLARootLiteralFirstSelection
open scoped Matrix.Norms.L2Operator

theorem FrozenPayload.feasible {p:Parameters} {A:CMatrix p.n} {s:MachineState} (h:FrozenPayload p A s) (normA:‖A‖≤1):
    (physicalB p.n s).charpoly.discr≠0 ∧ ‖physicalB p.n s‖≤2 := by
  obtain ⟨scores,flags,ins,_⟩:=h.words
  have bw:matrix p.n s 120001=physicalB p.n s:=NLARootInstalledArrayViews.matrix_words s _ _
  have simple:=(charpoly_separable_iff_injective _ _ _ _ ins.inverse.2 ins.diagonalization).mpr ins.injective
  rw [bw] at simple
  have close:=ins.close;rw [bw] at close
  have bound:‖physicalB p.n s‖≤‖physicalB p.n s-A‖+‖A‖:=by
    calc ‖physicalB p.n s‖=‖(physicalB p.n s-A)+A‖:=by rw [sub_add_cancel]
         _ ≤ _ :=norm_add_le _ _
  exact ⟨NLABrentKungPencilAlgebra.monic_separable_discr_ne_zero _ (physicalB p.n s).charpoly_monic simple,
    by linarith only [bound,close,normA,p.delta_half]⟩
end NLARootBatch.MixedReference
end
