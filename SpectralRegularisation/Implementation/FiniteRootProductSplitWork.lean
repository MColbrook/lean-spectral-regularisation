module

public import SpectralRegularisation

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFiniteRootProductSplit
open scoped BigOperators

theorem product_prefix_tail {R : Type*} [CommMonoid R] (m k : ℕ) (hk : k ≤ m) (f : Fin m→R) :
    (∏ i : Fin m,f i)=
      (∏ i : Fin k,f (i.castLE hk))*(∏ j : Fin (m-k),f ⟨k+j.val,by omega⟩) := by
  obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le hk
  have hsub : k+l-k=l := by omega
  rw [Fin.prod_univ_add]
  congr 1
  apply Fintype.prod_equiv (finCongr hsub.symm)
  intro i
  rfl

theorem root_product_prefix_tail {K : Type*} [CommRing K] (m k : ℕ) (hk : k ≤ m) (a : Fin m→K) :
    (∏ i : Fin m,(Polynomial.X-Polynomial.C (a i)))=
      (∏ i : Fin k,(Polynomial.X-Polynomial.C (a (i.castLE hk))))*
        (∏ j : Fin (m-k),(Polynomial.X-Polynomial.C (a ⟨k+j.val,by omega⟩))) := by
  exact product_prefix_tail m k hk (fun i=>Polynomial.X-Polynomial.C (a i))

end NLAFiniteRootProductSplit
