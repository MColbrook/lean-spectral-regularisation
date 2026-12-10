module

public import SpectralRegularisation.Implementation.RootAssemblyPositiveTerminalChildWork
public import SpectralRegularisation.Implementation.RootAssemblyFinalWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootDepthTwo
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootAssemblyFinal
open scoped BigOperators Matrix.Norms.L2Operator

/-- Any positive terminal return, including the physically executed scalar
branch, satisfies the uniform estimates used in the recursion. -/
theorem quantities_of_positive_terminal {d:ℕ} (pos:0<d) {A:CMatrix d} {δ:ℝ} (hd:0<δ) (hu:δ<1/2)
    {o:Output d} (sys:ChildOutput A δ o) (post:Post d A δ o):∃ L:ℕ,Quantities A δ o L:=by
  by_cases sm:d=1
  · subst d
    obtain ⟨zero,basis,inv⟩:=post.1 rfl
    have mass:(∑ i:Fin 1,‖basisProjector o.eigenbasis o.inverseEigenbasis i‖)=1:=by
      rw [basis,inv];exact (scalar_child 0).2.1
    have gap:spectralGap (A+o.perturbation)=0:=by
      rw [spectralGap_eq_pairwise_inf _ _ _ _ sys.leftInverse sys.factorization sys.simple]
      have empty:{r:ℝ|∃ i j:Fin 1,i≠j ∧ r=‖o.eigenvalues i-o.eigenvalues j‖}=∅:=by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro r ⟨i,j,ne,_⟩
        exact ne (Subsingleton.elim _ _)
      simp [empty]
    refine ⟨1,by decide,?_,?_,?_,?_⟩
    · intro l hl
      have eq:l=0:=by omega
      rw [eq];norm_num
      apply (lt_div_iff₀ hd).mpr;linarith
    · rw [zero,norm_zero];positivity
    · rw [mass];norm_num
      apply (le_div_iff₀ hd).mpr;linarith
    · rw [gap];norm_num;positivity
  · exact (post.2 (by omega)).2
end NLARootDepthTwo
end
