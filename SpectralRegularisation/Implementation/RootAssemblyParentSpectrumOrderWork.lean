module


public import SpectralRegularisation.Implementation.RootAssemblyLiteralFlatOutputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridOrigin
open DeterministicSpectralRegularisation NLARootLiteralFirstSelection NLARootAssemblyRetainedCoordinates

theorem spectrum_in_original_order {n m:ℕ} (hm:m≤n) (A:CMatrix n) (sel parent:MachineState)
    (e:Fin m ↪ Fin n) (o:Output (n-m)) (z:ℂ) (mem:ℕ→ℝ) (base:ℕ)
    (left:∀ i:Fin m,readComplex mem base i.val=nodes n sel (e i))
    (right:∀ j:Fin (n-m),readComplex mem base (m+j.val)=2*o.eigenvalues j+z) :
    ∀ i:Fin n,readComplex mem base i.val=(assembledOutput hm A sel parent e o z).eigenvalues i:=by
  intro i
  obtain ⟨j,rfl⟩:=(cut hm).surjective i
  change readComplex mem base ((cut hm) j).val=(Sum.elim (nodes n sel ∘ e) (fun k=>2*o.eigenvalues k+z)) ((cut hm).symm ((cut hm) j))
  rw [Equiv.symm_apply_apply]
  cases j with
  | inl k=>exact left k
  | inr k=>exact right k

end NLARootAssemblyGridOrigin
end
