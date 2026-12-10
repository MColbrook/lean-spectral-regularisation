module


public import SpectralRegularisation.Implementation.RootAssemblyGridGapSpecWork
public import SpectralRegularisation.Implementation.RootAssemblyFirstStopWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridRadius
open DeterministicSpectralRegularisation
open scoped BigOperators

theorem nearest_full {n : ℕ} (hn : 2≤n) (old : ℕ→ℂ)
    (injective : Function.Injective (fun i : Fin n=>old i)) (bound : ∀ i : Fin n,‖old i‖≤2)
    (i : Fin n) : Nearest (old i) old n (NLASpectralBounds.nearestGap (fun j : Fin n=>old j) i) := by
  obtain ⟨_,⟨j,hji,hit⟩,lo⟩:=NLASpectralBounds.nearestGap_positive_attained_minimum
    (fun j : Fin n=>old j) injective i (NLASpectralBounds.fin_has_other_index hn i)
  have ne : old j≠old i := fun e=>hji (injective e)
  constructor
  · exact ⟨j,j.isLt,ne,hit.symm⟩
  · rw [hit]
    have h:=(norm_sub_le (old i) (old j)).trans (by linarith [bound i,bound j] : ‖old i‖+‖old j‖≤4)
    linarith
  · intro j hj ne
    apply lo ⟨j,hj⟩
    intro eq
    exact ne (congrArg (fun q : Fin n=>old q) eq)

theorem nearest_mass {p n : ℕ} (le : p≤n) (hn : 2≤n) (old : ℕ→ℂ)
    (injective : Function.Injective (fun j : Fin n=>old j)) (bound : ∀ j : Fin n,‖old j‖≤2)
    (labels : Fin p ↪ Fin n) :
    (∑ i : Fin p,(NLASpectralBounds.nearestGap (fun j : Fin n=>old j) (labels i))^2)≤64 := by
  let gaps:=fun i : Fin p=>NLASpectralBounds.nearestGap (fun j : Fin n=>old j) (labels i)
  have spec (i : Fin p) :=nearest_full hn old injective bound (labels i)
  apply (NLARootAssemblyGapPacking.gap_packing le (fun i : Fin p=>old (labels i)) gaps _ _ (fun i=>bound (labels i)) _).1
  · intro i;obtain ⟨j,_,_,e⟩:=(spec i).sample;change 0≤NLASpectralBounds.nearestGap _ _;rw [←e];exact norm_nonneg _
  · intro i;obtain ⟨j,hj,_,e⟩:=(spec i).sample
    change NLASpectralBounds.nearestGap _ _≤4
    rw [←e]
    exact (norm_sub_le _ _).trans (by linarith [bound (labels i),bound ⟨j,hj⟩])
  · intro i k ne
    rw [dist_eq_norm]
    exact (spec i).lower (labels k) (labels k).isLt (fun eq=>ne (labels.injective (injective eq).symm))

end NLARootAssemblyGridRadius
end
