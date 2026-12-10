module

public import SpectralRegularisation.Implementation.RootBatchReferenceAcceptedCellsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open scoped BigOperators

abbrev Offset (K:ℕ):=Fin (2*K+1)×Fin (2*K+1)
def offsetCell (K:ℕ) (I:GridKey) (v:Offset K):GridKey:=
  (I.1-(K:ℤ)+(v.1.val:ℤ),I.2-(K:ℤ)+(v.2.val:ℤ))

theorem offset_injective (K:ℕ) (I:GridKey):Function.Injective (offsetCell K I):=by
  intro u v eq
  apply Prod.ext
  · apply Fin.ext
    have a:=congrArg Prod.fst eq
    change I.1-(K:ℤ)+(u.1.val:ℤ)=I.1-(K:ℤ)+(v.1.val:ℤ) at a
    omega
  · apply Fin.ext
    have b:=congrArg Prod.snd eq
    change I.2-(K:ℤ)+(u.2.val:ℤ)=I.2-(K:ℤ)+(v.2.val:ℤ) at b
    omega

theorem neighbor_sum {K:ℕ} (I:GridKey) (selected:Finset GridKey) (inside:selected⊆neighbors K I)
    (F:GridKey→ℂ):
    (∑ v:Offset K,if offsetCell K I v∈selected then F (offsetCell K I v) else 0)=∑ J∈selected,F J:=by
  classical
  let f:=fun J=>if J∈selected then F J else 0
  have im:∑ J∈neighbors K I,f J=∑ v:Offset K,f (offsetCell K I v):=by
    unfold neighbors
    exact Finset.sum_image (fun x _ y _ eq=>(offset_injective K I) eq)
  rw [show (∑ v:Offset K,if offsetCell K I v∈selected then F (offsetCell K I v) else 0)=∑ J∈neighbors K I,f J from im.symm]
  change (∑ J∈neighbors K I,if J∈selected then F J else 0)=_
  rw [←Finset.sum_filter]
  congr 1;ext J;simp only [Finset.mem_filter];exact ⟨And.right,fun h=>⟨inside h,h⟩⟩

def unresolvedIndices {d:ℕ} (x:Fin d→ℂ) (z:ℂ) (T:ℕ):Finset (Fin d):=by
  classical
  exact Finset.univ.filter (fun i=>firstFar z (x i) T=none)

theorem singleton_part {d τ:ℕ} (x:Fin d→ℂ) (z:ℂ) (y:Fin d→ℂ) (i:Fin d)
    (sep:∀ a b:Fin d,a≠b → ((2:ℝ)^τ)⁻¹≤‖x a-x b‖):
    (if i∈unresolvedIndices x z (τ+14) then (1:ℂ) else 0)*
        (∑ j∈unresolvedIndices x z (τ+14),y j)=
      (if firstFar z (x i) (τ+14)=none then y i else 0):=by
  classical
  have in_iff(a:Fin d):a∈unresolvedIndices x z (τ+14) ↔ firstFar z (x a) (τ+14)=none:=by simp [unresolvedIndices]
  by_cases h:firstFar z (x i) (τ+14)=none
  · rw [if_pos ((in_iff i).mpr h),one_mul,if_pos h]
    apply Finset.sum_eq_single i
    · intro j hj neq;exact False.elim (neq (unresolved_unique x z sep ((in_iff j).mp hj) h))
    · intro bad;exact False.elim (bad ((in_iff i).mpr h))
  · rw [if_neg (fun t=>h ((in_iff i).mp t)),zero_mul,if_neg h]

end NLARootBatch.MomentGeometry
end
