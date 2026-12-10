module

public import SpectralRegularisation.Implementation.DiscriminantPadProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLADiscriminantPadAlgebra

theorem degree_lt_prefix (K n : ℕ) (hK : 0<K) (g : Polynomial ℂ)
    (hOld : g.degree<(K:WithBot ℕ)) (hSharp : g.natDegree ≤ 2*n-2) :
    g.degree<((min K (2*n+1):ℕ):WithBot ℕ) := by
  have hNat:=NLAPhaseRadialCircleSetup.natDegree_lt_of_degree_lt K hK g hOld
  have hNew : g.natDegree<2*n+1 := by omega
  have hMin : g.natDegree<min K (2*n+1) := by omega
  exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hMin)

theorem truncate_prefix_eq_self (K n : ℕ) (hK : 0<K) (g : Polynomial ℂ)
    (hOld : g.degree<(K:WithBot ℕ)) (hSharp : g.natDegree ≤ 2*n-2) :
    NLANewtonReciprocal.truncate (min K (2*n+1)) g=g :=
  NLANewtonReciprocal.truncate_eq_self _ _ (degree_lt_prefix K n hK g hOld hSharp)

end NLADiscriminantPadAlgebra
